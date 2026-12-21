import Kleis

/-!
# The daemon

The process that holds credentials.  It reads the configuration, loads the
manifests and grants, opens the listening socket, and serves until it is
stopped.

Separate from `kleis` so that neither ships the other's job: the client can be
run by anybody, and the only program that ever decrypts a credential is this
one.
-/

open Kleis

/-- Report a startup failure and stop, rather than serving in a state where
some manifests loaded and others did not. -/
private def fail (message : String) : IO UInt32 := do
  let h ← IO.getStderr
  h.putStrLn s!"kleisd: {message}"
  h.flush
  return 1

def main (argv : List String) : IO UInt32 := do
  if argv.contains "--help" then
    IO.println "kleisd — the kleis daemon\n\nusage: kleisd [--check]\n\n\
      --check  load everything and report, without listening"
    return 0
  -- Nothing the daemon creates is anybody else's business: a file is created owner-only
  -- before anything restricts it further, so there is no moment at which it is not.
  -- What is meant to be shared (`Store.writePublic`, an issuer's token file) says so.
  let _ ← Store.setUmask 0o077
  try
    let config ← loadConfig
    let ctx ← Proxy.Context.create config
    if argv.contains "--check" then
      let registry ← ctx.registry.get
      Proxy.log s!"kleisd: {registry.manifests.size} service(s), {registry.grants.size} grant(s)"
      for m in registry.manifests do
        Proxy.log s!"kleisd:   {m.name} → {String.intercalate ", " m.hosts}"
      for g in registry.grants do
        Proxy.log s!"kleisd:   grant {g.name} → {g.service} via {g.credentialLabel}"
      -- A declared credential whose file is missing is reported now rather than when a
      -- request first needs it.
      for r in ← Credential.list do
        if let some file := r.secretFile then
          let present ← System.FilePath.pathExists file
          Proxy.log s!"kleisd:   credential {r.name} ← {file}{if present then "" else " (MISSING)"}"
      Proxy.log "kleisd: configuration is loadable"
      return 0
    -- A credential in an older record format works, but its configuration is not bound
    -- to its material until it is rewritten — unless the configuration requires a newer
    -- format, when it is not used at all.
    for r in ← Credential.list do
      if let some e := r.formatRefusal? config.requireFormat then
        Proxy.log s!"kleisd: {e}; it will be refused"
      else if r.secretFile.isNone && r.format < Credential.currentFormat then
        Proxy.log s!"kleisd: credential {r.name} is in record format {r.format}, whose \
          configuration is not authenticated; run `kleis credential migrate`"
    -- The issuers whose credentials this daemon keeps for them; see `Issuer.tokenFile`.
    let registry ← ctx.registry.get
    for issuer in config.issuers do
      if let some path ← Token.ensureIssuerToken registry issuer then
        Proxy.log s!"kleisd: minted the credential of issuer `{issuer.name}` into {path}"
    -- A request that was being sent when the daemon last stopped is not sent again.
    for id in ← Approval.recoverInterrupted do
      Proxy.log s!"kleisd: approval {id} was being sent when kleisd stopped; marked failed"
    Proxy.purgeApprovals ctx (← Approval.listMeta) (← Store.now)
    -- Nor does one whose token was revoked while it was down wait for a decision.
    Proxy.voidDeadApprovals ctx (← Approval.listMeta) (← Store.now)
    Proxy.serve ctx
    return 0
  catch e => fail (toString e)
