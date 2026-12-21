import Kleis.Credential.Secret
import Kleis.Crypto.Aead
import Kleis.Store

/-!
# The credential store

Credentials live encrypted under a master key, one file each.  What is *not*
encrypted is the record around them — the name, the service, the provider and
its settings — because the daemon has to list and route on those without
unlocking anything, and none of them is a secret.

The record is bound into the ciphertext as associated data: the whole of it —
name, service, provider, hosts and the provider's configuration (`aadOf`).  A
record whose material was moved in from another, or whose token endpoint, API
or command was changed after it was installed, no longer decrypts.  Encryption
alone would not have caught that.

## Record formats

A record written now is format 3 (`"format": 3`), whose binding covers the
configuration.  Formats 1 and 2, written before that, bound the name, service,
provider and (2) hosts but not the configuration; they are still read, and
are rewritten as format 3 when the credential is next installed or by
`kleis credential migrate` (`migrate`).  The format is itself bound: a record
claiming another format than the one it was sealed under does not decrypt.

## The master key

In order: `$KLEIS_STORE_KEY` (hex, for a machine), `$KLEIS_STORE_PASSPHRASE`
(stretched with PBKDF2 against a stored salt), or a key file generated on first
use.  The key file is the default because it is the one that works without the
owner being present, which a daemon restarting at three in the morning needs.
-/

namespace Kleis
namespace Credential

open LeanBiscuit

/-- The format records are written in. -/
def currentFormat : Nat := 3

/-- A stored credential, as it sits on disk. -/
structure Record where
  /-- The name a grant refers to, such as `github/chrisflav`. -/
  name : String
  /-- The service whose manifest governs it. -/
  service : String
  /-- Which provider turns the material into a live secret. -/
  provider : String
  /-- Provider settings.  Never secret: a client id and a token endpoint are
  configuration, and keeping them readable is what lets the daemon report on a
  credential it cannot currently decrypt. -/
  config : Json
  /-- When it was installed. -/
  created : Nat
  /-- The AEAD nonce, hex. -/
  nonce : String
  /-- The encrypted material, hex. -/
  ciphertext : String
  /-- For a credential declared in the configuration rather than installed: the file its
  material is read from, each time it is needed.  Empty `nonce` and `ciphertext`. -/
  secretFile : Option String := none
  /-- The hosts it may be spent on, exactly. Empty means every host its manifest binds the
  service's credential to, which is what every credential meant before this existed; for a
  service whose servers vary from account to account (`Extension.dynamicHosts`) it is
  required, so that one server's key is never sent to another. -/
  hosts : List String := []
  /-- The record format (see the module documentation): 3 for a record written now, whose
  binding covers `config`; 1 or 2 for one written before, read as `hosts` says. -/
  format : Nat := currentFormat
  deriving Inhabited

/-- May this credential be spent on a request for this host? The manifest's own binding is
checked separately (`Manifest.mayCredentialReach`); this is the account's, on top. -/
def Record.reaches (r : Record) (host : String) : Bool :=
  r.hosts.isEmpty || r.hosts.contains (host.toLower)

/-- Why a record may not be used when the configuration requires `required` as the oldest
record format (`Config.requireFormat`), or `none` if it may.  A declared credential has no
format: nothing of it is sealed. -/
def Record.formatRefusal? (r : Record) (required : Nat) : Option String :=
  if r.secretFile.isNone && r.format < required then
    some s!"the credential `{r.name}` is in record format {r.format}, and \
      `credentials.require_format` is {required}: run `kleis credential migrate`"
  else none

/-- Render a record as JSON. -/
def Record.toJson (r : Record) : Json :=
  .obj ([("name", .str r.name), ("service", .str r.service), ("provider", .str r.provider),
        ("config", r.config), ("created", .num (toString r.created)),
        ("nonce", .str r.nonce), ("ciphertext", .str r.ciphertext)]
    ++ (if r.format ≥ 3 then [("format", .num (toString r.format))] else [])
    ++ (if r.hosts.isEmpty then [] else [("hosts", .arr (r.hosts.map Json.str))]))

/-- Read a record from JSON. -/
def Record.ofJson (j : Json) : Except String Record := do
  let get (k : String) : Except String String := match j.str? k with
    | some v => .ok v
    | none => throw s!"a credential record needs `{k}`"
  pure { name := ← get "name", service := ← get "service", provider := ← get "provider"
         config := (j.field? "config").getD (.obj [])
         created := ((j.int? "created").getD 0).toNat
         nonce := ← get "nonce", ciphertext := ← get "ciphertext"
         hosts := ((j.arr? "hosts").filterMap Json.asString?).map (·.toLower)
         format := ← match j.field? "format" with
           | none => pure (if (j.arr? "hosts").isEmpty then 1 else 2)
           | some f => match f.asInt? with
             | some 3 => pure 3
             | _ => throw s!"unknown credential record format `{Json.render f}`" }

/-- What a record's ciphertext is bound to.  Changing any of it invalidates the
tag, so material cannot be moved between records, nor a record's configuration
— where its secret is sent, what is run to obtain it — changed under it. -/
def aadOf (r : Record) : Bytes :=
  -- Format 3 binds everything but the nonce and ciphertext, as one canonical JSON
  -- rendering: the configuration as it is stored, field order included.
  if r.format ≥ 3 then
    Bytes.ofString ("kleis/credential/v3\n" ++ Json.render (.obj [
      ("name", .str r.name), ("service", .str r.service), ("provider", .str r.provider),
      ("hosts", .arr (r.hosts.map Json.str)), ("config", r.config),
      ("created", .num (toString r.created))]))
  -- Formats 1 and 2, as they were sealed: 2 bound the hosts, 1 had none to bind.
  else if r.hosts.isEmpty then
    Bytes.ofString s!"kleis/credential/v1\n{r.name}\n{r.service}\n{r.provider}"
  else
    Bytes.ofString s!"kleis/credential/v2\n{r.name}\n{r.service}\n{r.provider}\n{",".intercalate r.hosts}"

/-- Resolve the master key, generating a key file if that is the route and
there is nothing there yet. -/
def masterKey : IO Bytes := do
  if let some hex ← IO.getEnv "KLEIS_STORE_KEY" then
    match Bytes.ofHex? (hex.trimAscii.toString) with
    | some k => if k.size == 32 then return k
                else throw (IO.userError "KLEIS_STORE_KEY must be 32 bytes of hex")
    | none => throw (IO.userError "KLEIS_STORE_KEY is not hexadecimal")
  let dataDir ← Dirs.data
  if let some pass ← IO.getEnv "KLEIS_STORE_PASSPHRASE" then
    let saltPath := dataDir / "store.salt"
    let salt ← match ← Store.readBin? saltPath with
      | some s => pure s
      | none => do
        let s ← Store.randomBytes 16
        Store.writeSecret saltPath s
        pure s
    return Aead.pbkdf2 (Bytes.ofString pass) salt Aead.defaultIterations 32
  let keyPath := dataDir / "store.key"
  match ← Store.readBin? keyPath with
  | some k => if k.size == 32 then return k
              else throw (IO.userError s!"{keyPath} is not a 32 byte key")
  | none => do
    let k ← Store.randomBytes 32
    Store.writeSecret keyPath k
    return k

/-- The file a credential lives in.  The name is hashed rather than used as a
path, so that a name containing a slash — which every sensible naming scheme
has — cannot escape the directory. -/
def pathOf (name : String) : IO System.FilePath := do
  let digest := Bytes.toHex (Bytes.take (Sha256.hash (Bytes.ofString name)) 16)
  return (← Dirs.credentials) / s!"{digest}.json"

/-- Install a credential, replacing any of the same name, in the current format. -/
def save (name service provider : String) (config : Json) (material : Secret)
    (hosts : List String := []) (created : Option Nat := none) : IO Unit := do
  let key ← masterKey
  let nonce ← Store.randomBytes 12
  let skeleton : Record :=
    { name, service, provider, config, created := ← created.getDM Store.now
      nonce := Bytes.toHex nonce, ciphertext := "", hosts := hosts.map (·.toLower)
      format := currentFormat }
  let sealed := Aead.encrypt key nonce (aadOf skeleton) (Secret.reveal material)
  let record := { skeleton with ciphertext := Bytes.toHex sealed }
  Store.writeSecret (← pathOf name) (Bytes.ofString (Json.render record.toJson))

/-- Credentials declared in `$KLEIS_HOME/config/credentials/*.toml`, whose material
is a file kleis reads rather than ciphertext it holds:

```toml
name        = "github/orchestra-pat"
service     = "github"
provider    = "static"
secret_file = "/run/secrets/kleis_github_pat"
[config]                  # provider settings, as for `kleis credential add --config`
```

This is for a deployment whose secrets already have a home — sops on NixOS, a
Kubernetes secret, a systemd credential — where a second, encrypted copy in
kleis's own store would be one more thing to rotate and one more place for the
two to disagree.  The file is read when the credential is spent, so a rotation
needs no restart; it is never copied anywhere kleis writes. -/
def declared : IO (Array Record) := do
  let dir := (← Dirs.config) / "credentials"
  let mut out : Array Record := #[]
  for f in ← Store.listFiles dir "toml" do
    let text ← IO.FS.readFile f
    match Toml.parse text with
    | .error e => throw (IO.userError s!"{f}: {e}")
    | .ok j =>
      let some name := j.str? "name" | throw (IO.userError s!"{f}: a credential needs a `name`")
      let some service := j.str? "service"
        | throw (IO.userError s!"{f}: a credential needs a `service`")
      let some secretFile := j.str? "secret_file"
        | throw (IO.userError s!"{f}: a declared credential needs a `secret_file`")
      let hosts := ((j.arr? "hosts").filterMap Json.asString?).map (·.toLower)
      if hosts.any (fun h => h.isEmpty || h.contains '*') then
        throw (IO.userError s!"{f}: `hosts` lists exact host names, not patterns")
      out := out.push { name, service, provider := (j.str? "provider").getD "static"
                        config := (j.field? "config").getD (.obj []), created := 0
                        nonce := "", ciphertext := "", secretFile := some secretFile, hosts }
  return out

/-- Read a record without decrypting it. -/
def load? (name : String) : IO (Option Record) := do
  if let some r := (← declared).find? (·.name == name) then return some r
  match ← Store.read? (← pathOf name) with
  | none => return none
  | some text =>
    match Json.parse text >>= fun j => Record.ofJson j with
    | .ok r => return some r
    | .error e => throw (IO.userError s!"the credential `{name}` is corrupt: {e}")

/-- Every credential, declared and installed. -/
def list : IO (Array Record) := do
  let files ← Store.listFiles (← Dirs.credentials) "json"
  let mut out : Array Record := ← declared
  for f in files do
    if let some text ← Store.read? f then
      if let .ok r := Json.parse text >>= fun j => Record.ofJson j then
        out := out.push r
  return out

/-- Decrypt a record's material.

A failure here is reported as a bad master key rather than a bad file: those
are the same event from the daemon's point of view, and guessing which it was
would be telling an attacker whether a key was close. -/
def unlock (r : Record) : IO Secret := do
  if let some path := r.secretFile then
    match ← Store.readBin? path with
    | some bytes => return Secret.ofBytes bytes
    | none => throw (IO.userError s!"the credential `{r.name}` reads `{path}`, which is not there")
  let key ← masterKey
  let some nonce := Bytes.ofHex? r.nonce
    | throw (IO.userError s!"the credential `{r.name}` has a malformed nonce")
  let some sealed := Bytes.ofHex? r.ciphertext
    | throw (IO.userError s!"the credential `{r.name}` has malformed ciphertext")
  match Aead.decrypt? key nonce (aadOf r) sealed with
  | some plain => return Secret.ofBytes plain
  | none => throw (IO.userError
      s!"the credential `{r.name}` could not be decrypted: wrong master key, or the file was altered")

/-- Rewrite every installed credential still in an older format (`Record.format`) in the
current one, after checking that it decrypts under the binding it was sealed with.  The
names rewritten, and those that would not decrypt — left as they are — with the reason. -/
def migrate : IO (List String × List (String × String)) := do
  let mut done : List String := []
  let mut failed : List (String × String) := []
  for f in ← Store.listFiles (← Dirs.credentials) "json" do
    let some text ← Store.read? f | continue
    match Json.parse text >>= fun j => Record.ofJson j with
    | .error e => failed := failed ++ [(f.toString, e)]
    | .ok r =>
      if r.format ≥ currentFormat then continue
      try
        let material ← unlock r
        save r.name r.service r.provider r.config material r.hosts (created := some r.created)
        done := done ++ [r.name]
      catch e => failed := failed ++ [(r.name, toString e)]
  return (done, failed)

/-- Remove a credential. -/
def remove (name : String) : IO Bool := do
  let p ← pathOf name
  if ← p.pathExists then
    IO.FS.removeFile p
    return true
  else return false

end Credential
end Kleis
