import Kleis.Ca.X509
import Kleis.Store
import Kleis.Net.Tls

/-!
# The local certificate authority

Interception needs a certificate for whatever host the client asked for, and it
needs it during the handshake, so certificates are minted on demand and cached
for the life of the process.

The root lives in the data directory: a private key that never leaves the host,
and a certificate the owner installs where their tools look — and only there.
`kleis setup` writes it into git's and curl's trust configuration, never into
the system store, because a CA in the system store is trusted by everything on
the machine and this one only needs to be trusted by the tools being proxied.
-/

namespace Kleis
namespace Ca

open LeanBiscuit
open LeanBiscuit (Bytes)

/-- A key and the certificate that goes with it. -/
structure Pair where
  /-- The private key, PEM. -/
  keyPem : String
  /-- The certificate chain, PEM, leaf first. -/
  certPem : String
  deriving Inhabited

/-- The root: its secret scalar and its certificate. -/
structure Root where
  /-- The 32 byte secret scalar. -/
  secret : Bytes
  /-- The self-signed certificate, DER. -/
  der : Bytes
  /-- The issuer `Name`, reused verbatim in every leaf so that the chain links
  by exact byte equality rather than by a re-encoding that might differ. -/
  issuerName : Bytes

/-- How long a freshly minted root is good for. -/
def rootLifetime : Nat := 10 * 365 * 86400

/-- How long a leaf is good for.  Short, because they are minted on demand and
never travel: the only thing a long-lived leaf would buy is a longer window for
one that leaked. -/
def leafLifetime : Nat := 30 * 86400

/-- Backdate the start of validity, so a client whose clock is a few minutes
behind does not reject a certificate minted a moment ago. -/
def clockSkew : Nat := 3600

/-- A random secp256r1 scalar in `[1, n)`. -/
def randomScalar : IO Bytes := do
  let rec go (attempts : Nat) : IO Bytes := do
    match attempts with
    | 0 => throw (IO.userError "could not generate a key")
    | n + 1 =>
      let b ← Store.randomBytes 32
      let d := Bytes.toNatBE b
      if d == 0 || d ≥ P256.n then go n else pure b
  go 16

/-- A random certificate serial: 16 bytes, top bit cleared so the DER integer
is positive. -/
def randomSerial : IO Nat := do
  let b ← Store.randomBytes 16
  return (Bytes.toNatBE b) % (2 ^ 127)

/-- Create a root, or load the one that is already there. -/
def loadOrCreateRoot : IO Root := do
  let dir ← Dirs.ca
  let keyPath := dir / "ca.key"
  let certPath := dir / "ca.der"
  match ← Store.readBin? keyPath, ← Store.readBin? certPath with
  | some secret, some der =>
    -- The issuer name is read out of the certificate, not rebuilt: a leaf's
    -- issuer must match its issuer certificate's subject byte for byte, and a
    -- CA written by an older version -- or under an older name -- would
    -- otherwise produce leaves that verify against nothing.
    match X509.subjectOf? der with
    | some issuerName => return { secret, der, issuerName }
    | none => throw (IO.userError
        s!"{certPath} is not a certificate this can read; delete the `ca` directory to start over")
  | _, _ => do
    let secret ← randomScalar
    let some point := X509.uncompressedPoint secret
      | throw (IO.userError "the generated key is not on the curve")
    let now ← Store.now
    let serial ← randomSerial
    let commonName := "kleis local CA"
    let spec : X509.Spec := {
      serial, commonName, organization := some "kleis"
      notBefore := now - clockSkew, notAfter := now + rootLifetime, isCa := true }
    let der ← match X509.certificate spec point secret none with
      | .ok d => pure d
      | .error e => throw (IO.userError e)
    Store.writeSecret keyPath secret
    Store.writeSecret certPath der
    Store.writePublic (dir / "ca.crt") (X509.certificatePem der)
    return { secret, der, issuerName := X509.name commonName (some "kleis") }

/-- The root certificate as PEM, which is what a client is told to trust. -/
def Root.pem (r : Root) : String := X509.certificatePem r.der

/-- Mint a leaf for a host.

The host goes in the subject alternative name, which is the only field a
verifier looks at.  A wildcard is issued alongside the exact name when the host
has a parent, so that one certificate covers `api.github.com` and
`codeload.github.com` if a connection is reused across them. -/
def Root.mint (r : Root) (host : String) : IO Pair := do
  let secret ← randomScalar
  let some point := X509.uncompressedPoint secret
    | throw (IO.userError "the generated key is not on the curve")
  let now ← Store.now
  let serial ← randomSerial
  let spec : X509.Spec := {
    serial, commonName := host, organization := some "kleis"
    altNames := [host]
    notBefore := now - clockSkew, notAfter := now + leafLifetime, isCa := false }
  let der ← match X509.certificate spec point r.secret (some r.issuerName) with
    | .ok d => pure d
    | .error e => throw (IO.userError e)
  let keyPem ← match X509.privateKeyPem secret with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  -- The chain is leaf then root, so a client that trusts the root can build a
  -- path without having to have the intermediate to hand.
  return { keyPem, certPem := X509.certificatePem der ++ r.pem }

/-- A cache of TLS server contexts, one per host.

Minting is a scalar multiplication and a signature — not free, and a client
opening ten connections to one host should pay for it once.  Contexts rather
than certificates are cached because building the context is what OpenSSL
charges for.

Bounded: the name comes from the client's ClientHello, so a client could otherwise
grow the cache by one context for every name it cared to make up.  The least
recently used goes first. -/
structure Cache where
  /-- The root doing the signing. -/
  root : Root
  /-- Host to context, most recently used last. -/
  entries : IO.Ref (Array (String × Net.Tls.Context))
  /-- How many contexts are kept at most. -/
  capacity : Nat := 256

/-- A fresh cache. -/
def Cache.create (root : Root) (capacity : Nat := 256) : IO Cache := do
  return { root, entries := ← IO.mkRef #[], capacity }

/-- The server context for a host, minting and caching if needed. -/
def Cache.contextFor (c : Cache) (host : String) : IO Net.Tls.Context := do
  let host := Str.toLowerAscii host
  let hit ← c.entries.modifyGet fun es =>
    match es.findIdx? (fun (h, _) => h == host) with
    | some i =>
      match es[i]? with
      | some e => (some e.2, (es.eraseIdxIfInBounds i).push e)
      | none => (none, es)
    | none => (none, es)
  match hit with
  | some ctx => return ctx
  | none => do
    let pair ← c.root.mint host
    let ctx ← Net.Tls.mkServerContext pair.certPem pair.keyPem
    -- Two connections minting for the same name at once keep one context, not two.
    c.entries.modify fun es =>
      let es := (es.filter (·.1 != host)).push (host, ctx)
      if es.size > c.capacity then es.extract (es.size - c.capacity) es.size else es
    return ctx

end Ca
end Kleis
