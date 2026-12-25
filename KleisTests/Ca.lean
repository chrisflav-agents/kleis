import KleisTests.Harness

/-! # Certificates and TLS

These need the FFI, so they only run in the compiled test binary — the
interpreter cannot resolve statically linked symbols. -/

namespace KleisTests

open Kleis LeanBiscuit

/-- A private key from a fixed seed, so a failure is reproducible. -/
private def fixedSecret : Bytes := Bytes.ofList (List.replicate 32 (3 : UInt8))

def caTests : IO Unit := do
  group "DER"
  checkEq "short length" (Bytes.toHex (Der.length 5)) "05"
  checkEq "long length" (Bytes.toHex (Der.length 300)) "82012c"
  checkEq "an integer with the top bit set gets a leading zero"
    (Bytes.toHex (Der.integer 128)) "02020080"
  checkEq "a small integer does not" (Bytes.toHex (Der.integer 1)) "020101"
  checkEq "zero" (Bytes.toHex (Der.integer 0)) "020100"
  -- 1.2.840.10045.4.3.2, the OID every certificate here is signed under.
  checkEq "object identifier" (Bytes.toHex (Der.oid "1.2.840.10045.4.3.2"))
    "06082a8648ce3d040302"
  checkEq "boolean true is 0xff" (Bytes.toHex (Der.bool true)) "0101ff"

  group "X.509"
  match X509.uncompressedPoint fixedSecret with
  | none => check "a public point is computed" false
  | some point => do
    check "a public point is computed" true
    checkEq "uncompressed form" point.size 65
    checkEq "uncompressed tag" (point[0]!) 4
    let spec : X509.Spec := {
      serial := 12345, commonName := "example.test", organization := some "kleis"
      altNames := ["example.test", "127.0.0.1"]
      notBefore := 1700000000, notAfter := 1800000000, isCa := false }
    match X509.certificate spec point fixedSecret none with
    | .error e => check "a certificate is built and signed" false e
    | .ok der => do
      check "a certificate is built and signed" true
      -- The signature is over the TBS, so it must verify against the key.
      let body := X509.tbs spec point point (X509.name "example.test" (some "kleis"))
      check "the certificate is longer than what it signs" (der.size > body.size)
  match X509.privateKeyPem fixedSecret with
  | .error e => check "a private key renders as PEM" false e
  | .ok pem => do
    check "a private key renders as PEM" (pem.startsWith "-----BEGIN PRIVATE KEY-----")
    check "and ends properly" (pem.endsWith "-----END PRIVATE KEY-----\n")

  group "a certificate describes its own subject"
  -- The bug this guards: the issuer name used to be rebuilt from a constant
  -- rather than read from the CA certificate, so renaming the organisation --
  -- or loading a CA an older version wrote -- produced leaves whose issuer did
  -- not match any subject, and nothing could build a path to them.
  match X509.uncompressedPoint fixedSecret with
  | none => check "a point is computed" false
  | some point => do
    let name := X509.name "example CA" (some "someorg")
    let spec : X509.Spec := {
      serial := 7, commonName := "example CA", organization := some "someorg"
      notBefore := 1700000000, notAfter := 1800000000, isCa := true }
    match X509.certificate spec point fixedSecret none with
    | .error e => check "a CA certificate is built" false e
    | .ok der =>
      check "a CA certificate is built" true
      match X509.subjectOf? der with
      | none => check "its subject can be read back" false
      | some subject => do
        check "its subject can be read back" true
        -- Byte-identical, because that is what a verifier compares.
        checkEq "and is exactly what was encoded"
          (Bytes.toHex subject) (Bytes.toHex name)
    -- A certificate carrying a *different* name must read back that one, not
    -- whatever the program would construct today.
    let other : X509.Spec := { spec with commonName := "old name", organization := some "oldorg" }
    match X509.certificate other point fixedSecret none with
    | .error _ => check "a differently named CA is built" false
    | .ok der =>
      checkEq "the name read back follows the certificate, not the code"
        ((X509.subjectOf? der).map Bytes.toHex)
        (some (Bytes.toHex (X509.name "old name" (some "oldorg"))))

  group "the local CA (FFI)"
  let root ← Ca.loadOrCreateRoot
  check "a root exists" (root.der.size > 100)
  check "its PEM is a certificate" (root.pem.startsWith "-----BEGIN CERTIFICATE-----")
  let leaf ← root.mint "github.com"
  check "a leaf is minted" (leaf.certPem.startsWith "-----BEGIN CERTIFICATE-----")
  -- The chain is leaf then root, so a client that trusts the root can build a
  -- path without holding anything else.
  check "the chain carries the root too"
    ((leaf.certPem.splitOn "-----BEGIN CERTIFICATE-----").length == 3)
  -- OpenSSL reading them back is the real test of the encoder.
  let _ ← Net.Tls.mkServerContext leaf.certPem leaf.keyPem
  check "OpenSSL accepts the certificate and key together" true

def tlsTests : IO Unit := do
  group "TLS through the whole stack (FFI)"
  let root ← Ca.loadOrCreateRoot
  let cache ← Ca.Cache.create root
  let caFile := ((← Dirs.ca) / "ca.crt").toString
  Store.writePublic (System.FilePath.mk caFile) root.pem
  let (server, port) ← Net.Tcp.listen "127.0.0.1" 0

  let serverTask ← IO.asTask (prio := .dedicated) do
    let raw ← Net.Tcp.accept server
    let (hello, sni) ← Proxy.peekSni raw
    let ctx ← cache.contextFor (sni.getD "localhost")
    let tls ← Net.tlsServer ctx raw hello
    let request ← tls.read 4096
    tls.write (Bytes.ofString s!"echo:{Kleis.Bytes.toStringLossy request}")
    tls.close
    pure (sni.getD "")

  let clientCtx ← Net.Tls.mkClientContext caFile
  let raw ← Net.Tcp.connect "127.0.0.1" port
  let tls ← Net.tlsClient clientCtx raw "github.com"
  tls.write (Bytes.ofString "hello")
  let response ← tls.read 4096
  tls.close
  checkEq "a request survives the tunnel" (Kleis.Bytes.toStringLossy response) "echo:hello"
  match ← IO.wait serverTask with
  | .ok sni => checkEq "the server read the SNI before choosing a certificate" sni "github.com"
  | .error e => check "the server side completed" false (toString e)

  -- A client that does not trust the CA must fail, or none of the above means
  -- anything.  The system trust store is the right negative case: a locally
  -- minted CA is definitively not in it.
  let (server2, port2) ← Net.Tcp.listen "127.0.0.1" 0
  let rejectTask ← IO.asTask (prio := .dedicated) do
    let raw ← Net.Tcp.accept server2
    try
      let (hello, sni) ← Proxy.peekSni raw
      let ctx ← cache.contextFor (sni.getD "localhost")
      let tls ← Net.tlsServer ctx raw hello
      tls.close
    catch _ => raw.close
  let strictCtx ← Net.Tls.mkClientContext ""
  let raw2 ← Net.Tcp.connect "127.0.0.1" port2
  let rejected ← try
      let _ ← Net.tlsClient strictCtx raw2 "github.com"
      pure false
    catch _ => pure true
  -- Closing is what lets the server side see the end and stop; a test that
  -- leaks a blocked thread hangs the whole run at exit.
  raw2.close
  let _ ← IO.wait rejectTask
  check "an untrusted CA is rejected by the client" rejected

/-- A leaf for `names`, valid from `notBefore` to `notAfter`, signed by `issuerSecret` under
`issuerName`: the chain a server presents (leaf, then `issuerPem`) and its key. -/
private def leafFor (issuerSecret issuerName : Bytes) (issuerPem : String) (names : List String)
    (notBefore notAfter : Nat) : IO Ca.Pair := do
  let secret ← Ca.randomScalar
  let some point := X509.uncompressedPoint secret
    | throw (IO.userError "the generated key is not on the curve")
  let spec : X509.Spec := {
    serial := ← Ca.randomSerial, commonName := names.headD "", organization := some "kleis"
    altNames := names, notBefore, notAfter, isCa := false }
  let der ← IO.ofExcept (X509.certificate spec point issuerSecret (some issuerName))
  let keyPem ← IO.ofExcept (X509.privateKeyPem secret)
  return { keyPem, certPem := X509.certificatePem der ++ issuerPem }

/-- What the client tries to send after the handshake, whatever became of it. -/
private def secretRequest : Bytes := Bytes.ofString "Authorization: Bearer secret"

/-- What became of a client session that met a server presenting a given chain. -/
private structure Meeting where
  /-- How the client's handshake ended. -/
  progress : Net.Tls.Progress
  /-- Why, if it failed. -/
  error : String
  /-- How the client's write afterwards ended: how much it took, or why it refused. -/
  wrote : Except String UInt32
  /-- The application bytes the server read after it, all it had to read. -/
  received : Bytes
  /-- Why the server's read failed, if it did: a failure is not a read of nothing. -/
  readError : Option String

/-- A client session for `host` trusting `clientCtx`, against a server presenting `pair`, run
face to face over the sessions' memory BIOs; then the client tries to send a request anyway,
and whatever it put on the wire goes to the server. -/
private def meet (clientCtx : Net.Tls.Context) (host : String) (pair : Ca.Pair) : IO Meeting := do
  let server ← Net.Tls.mkSession (← Net.Tls.mkServerContext pair.certPem pair.keyPem) true ""
  let client ← Net.Tls.mkSession clientCtx false host
  let mut progress := Net.Tls.Progress.wantMore
  for _ in [0:16] do
    progress ← Net.Tls.handshake client
    let toServer ← Net.Tls.pull client
    if toServer.size > 0 then Net.Tls.feed server toServer
    let _ ← Net.Tls.handshake server
    let toClient ← Net.Tls.pull server
    if toClient.size > 0 then Net.Tls.feed client toClient
    if progress != .wantMore then break
  let error ← Net.Tls.lastError client
  let wrote ← try Except.ok <$> Net.Tls.writeRaw client secretRequest
    catch e => pure (.error (toString e))
  -- Delivered whether or not the write failed: what the client would send is what is checked.
  let toServer ← Net.Tls.pull client
  if toServer.size > 0 then
    try Net.Tls.feed server toServer catch _ => pure ()
  let _ ← try Net.Tls.handshake server catch _ => pure .failed
  let mut received := ByteArray.empty
  let mut readError := none
  for _ in [0:4] do
    match ← (try Except.ok <$> Net.Tls.readRaw server 4096 catch e => pure (.error (toString e))) with
    | .ok b =>
      if b.size == 0 then break
      received := received ++ b
    | .error e => readError := some e; break
  return { progress, error, wrote, received, readError }

def tlsRefusalTests : IO Unit := do
  group "the TLS client refuses a server it cannot verify (FFI)"
  let root ← Ca.loadOrCreateRoot
  let caFile := ((← Dirs.ca) / "ca.crt").toString
  Store.writePublic (System.FilePath.mk caFile) root.pem
  let clientCtx ← Net.Tls.mkClientContext caFile
  let now ← Store.now
  let valid (names : List String) := leafFor root.secret root.issuerName root.pem names
    (now - 3600) (now + 86400)
  let refused (what : String) (m : Meeting) (reason : String) : IO Unit := do
    check s!"{what}: the handshake fails" (m.progress == .failed) (repr m.progress |>.pretty)
    check s!"{what}: saying why" ((m.error.splitOn reason).length > 1) m.error
    check s!"{what}: the client's write afterwards fails" (m.wrote matches .error _)
      (match m.wrote with | .ok n => s!"it took {n} bytes" | .error _ => "")
    check s!"{what}: and the server receives no application bytes" (m.received.size == 0)
      s!"{m.received.size} bytes"

  -- The case every refusal below is measured against: a correct chain is accepted.
  let good ← meet clientCtx "api.example.test" (← valid ["api.example.test"])
  check "a certificate for the host from the trusted CA is accepted" (good.progress == .done)
    good.error
  check "and what the client writes then reaches the server"
    (good.wrote matches .ok _ && good.received == secretRequest && good.readError.isNone)
    s!"{good.received.size} bytes, {good.readError}"
  let byIp ← meet clientCtx "127.0.0.1" (← valid ["127.0.0.1"])
  check "an IP address is checked against the certificate's IP addresses" (byIp.progress == .done)
    byIp.error

  refused "a certificate for another host"
    (← meet clientCtx "api.example.test" (← valid ["other.example.test"])) "hostname mismatch"
  refused "a certificate for another IP address"
    (← meet clientCtx "127.0.0.2" (← valid ["127.0.0.1"])) "IP address mismatch"

  -- A CA nobody told the client to trust, with a leaf for exactly the right name.
  let otherSecret ← Ca.randomScalar
  let some otherPoint := X509.uncompressedPoint otherSecret
    | check "an untrusted CA is generated" false
  let otherName := X509.name "untrusted test CA" (some "kleis")
  let otherSpec : X509.Spec := {
    serial := ← Ca.randomSerial, commonName := "untrusted test CA", organization := some "kleis"
    notBefore := now - 3600, notAfter := now + 86400, isCa := true }
  let otherDer ← IO.ofExcept (X509.certificate otherSpec otherPoint otherSecret)
  let untrusted ← leafFor otherSecret otherName (X509.certificatePem otherDer)
    ["api.example.test"] (now - 3600) (now + 86400)
  refused "a certificate from an untrusted CA, its root sent along"
    (← meet clientCtx "api.example.test" untrusted) "self-signed certificate in certificate chain"
  let untrustedLeaf ← leafFor otherSecret otherName "" ["api.example.test"]
    (now - 3600) (now + 86400)
  refused "a certificate from an untrusted CA, alone"
    (← meet clientCtx "api.example.test" untrustedLeaf) "unable to get local issuer certificate"

  let expired ← leafFor root.secret root.issuerName root.pem ["api.example.test"]
    (now - 2 * 86400) (now - 86400)
  refused "an expired certificate" (← meet clientCtx "api.example.test" expired)
    "certificate has expired"
  let early ← leafFor root.secret root.issuerName root.pem ["api.example.test"]
    (now + 86400) (now + 2 * 86400)
  refused "a certificate not valid yet" (← meet clientCtx "api.example.test" early)
    "certificate is not yet valid"

  -- OpenSSL 4 checks a name's syntax when it is set, before anything is sent: a name no
  -- certificate could carry fails the session there, with no handshake at all.
  for (what, host) in [("a trailing dot", "api.example.test."), ("an empty label", "api..test"),
                       ("a space", "api example.test")] do
    let message ← try
        let _ ← Net.Tls.mkSession clientCtx false host
        pure ""
      catch e => pure (toString e)
    check s!"a host with {what} is refused when the session is created"
      ((message.splitOn "could not set the host").length > 1) message

end KleisTests
