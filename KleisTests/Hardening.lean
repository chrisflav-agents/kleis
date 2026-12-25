import KleisTests.Harness
import Kleis

/-! # Input validation and storage hardening

The credential record format, the URLs the daemon calls itself, the TOML and `listen`
syntax, the addresses a blind tunnel is kept from, the connection cap, the approval page's
rendering of invisible characters, and what a held record keeps once it is final. -/

namespace KleisTests

open Kleis LeanBiscuit

/-- A socket address from a literal. -/
private def addr (s : String) : Option Std.Net.SocketAddress :=
  match Std.Net.IPv4Addr.ofString s with
  | some a => some (.v4 { addr := a, port := 443 })
  | none => (Std.Net.IPv6Addr.ofString s).map fun a => .v6 { addr := a, port := 443 }

/-- Does decrypting this record fail? -/
private def refuses (r : Credential.Record) : IO Bool := do
  try let _ ← Credential.unlock r; return false
  catch _ => return true

/-- Rewrite an installed credential's file through `edit` on its JSON. -/
private def editRecord (name : String) (edit : Json → Json) : IO Unit := do
  let path ← Credential.pathOf name
  let some text ← Store.read? path | throw (IO.userError s!"no record for {name}")
  let j ← IO.ofExcept (Json.parse text)
  Store.writeSecret path (Bytes.ofString (Json.render (edit j)))

/-- Replace (or add, or with `none` drop) one field of a JSON object. -/
private def setField (j : Json) (k : String) (v : Option Json) : Json :=
  match j with
  | .obj fs =>
    let rest := fs.filter (·.1 != k)
    .obj (match v with | some v => rest ++ [(k, v)] | none => rest)
  | other => other

/-- Write a record sealed the way formats 1 and 2 were, with no `format` field. -/
private def saveLegacy (name : String) (config : Json) (hosts : List String) (secret : String) :
    IO Unit := do
  let key ← Credential.masterKey
  let nonce ← Store.randomBytes 12
  let format := if hosts.isEmpty then 1 else 2
  let r : Credential.Record := { name, service := "github", provider := "oauth2", config
                                 created := 1700000000, nonce := Bytes.toHex nonce
                                 ciphertext := "", hosts, format }
  let sealed := Aead.encrypt key nonce (Credential.aadOf r) (Bytes.ofString secret)
  let j := setField { r with ciphertext := Bytes.toHex sealed }.toJson "format" none
  Store.writeSecret (← Credential.pathOf name) (Bytes.ofString (Json.render j))

def hardeningTests : IO Unit := do
  group "credential records bind their configuration"
  let config : Json := .obj [("token_endpoint", .str "https://oauth.example.org/token"),
                             ("client_id", .str "kleis")]
  let name := "test/format-3"
  -- What is bound is the configuration as stored, so it must read back exactly as written:
  -- escapes, non-ASCII text, numbers as they were spelled, nesting.
  let awkward := "test/format-3-awkward"
  Credential.save awkward "github" "exec" (.obj [
      ("command", .str "/usr/bin/env"), ("note", .str "a \"b\" é\n\t\\ 😀"),
      ("lifetime", .num "1.50e2"), ("args", .arr [.str "x", .obj [("y", .null), ("z", .bool true)]])])
    (Credential.Secret.ofString "s")
  match ← Credential.load? awkward with
  | some r => check "an awkward configuration reads back and decrypts" !(← refuses r)
  | none => check "the awkward record is there" false
  let _ ← Credential.remove awkward
  Credential.save name "github" "oauth2" config (Credential.Secret.ofString "refresh-1")
  let some r ← Credential.load? name | check "the record is there" false; return
  checkEq "a record is written in format 3" r.format 3
  check "and decrypts" !(← refuses r)
  let raw := (← Store.read? (← Credential.pathOf name)).getD ""
  check "the format is on disk" ((raw.splitOn "\"format\": 3").length == 2)
  let original := (← Store.read? (← Credential.pathOf name)).getD ""
  let restore := Store.writeSecret (← Credential.pathOf name) (Bytes.ofString original)
  let tampered : List (String × (Json → Json)) := [
    ("a changed token endpoint", fun j => setField j "config"
      (some (.obj [("token_endpoint", .str "https://elsewhere.example.org/token"),
                   ("client_id", .str "kleis")]))),
    ("an added configuration field", fun j => setField j "config"
      (some (.obj [("token_endpoint", .str "https://oauth.example.org/token"),
                   ("client_id", .str "kleis"), ("command", .str "/bin/sh")]))),
    ("a changed provider", fun j => setField j "provider" (some (.str "exec"))),
    ("added hosts", fun j => setField j "hosts" (some (.arr [.str "elsewhere.example.org"]))),
    ("a changed creation time", fun j => setField j "created" (some (.num "1"))),
    ("the format dropped, to pass for format 1", fun j => setField j "format" none)]
  for (what, edit) in tampered do
    editRecord name edit
    match ← Credential.load? name with
    | some r' => check s!"{what} does not decrypt" (← refuses r')
    | none => check s!"{what}: the record reads" false
    restore
  editRecord name fun j => setField j "format" (some (.num "4"))
  let unknown ← try let _ ← Credential.load? name; pure false catch _ => pure true
  check "an unknown format is refused" unknown
  restore

  group "older credential records"
  let v1 := "test/format-1"
  let v2 := "test/format-2"
  saveLegacy v1 config [] "refresh-v1"
  saveLegacy v2 config ["oauth.example.org"] "refresh-v2"
  for (n, f, secret) in [(v1, 1, "refresh-v1"), (v2, 2, "refresh-v2")] do
    match ← Credential.load? n with
    | some r =>
      checkEq s!"a format {f} record reads as format {f}" r.format f
      let plain ← try pure (some (← Credential.unlock r)) catch _ => pure none
      check s!"and still decrypts" ((plain.map (Bytes.toStringLossy ·.reveal)) == some secret)
    | none => check s!"the format {f} record is there" false
  group "a configuration may refuse older credential records"
  let required (src : String) : Option Nat := (Config.ofToml src).toOption.map (·.requireFormat)
  checkEq "by default every format is used" (required "") (some 0)
  checkEq "`require_format = 3` is read" (required "[credentials]\nrequire_format = 3\n") (some 3)
  checkEq "a format there is not is a configuration error"
    (required "[credentials]\nrequire_format = 4\n") none
  checkEq "so is zero" (required "[credentials]\nrequire_format = 0\n") none
  for (n, f) in [(v1, 1), (v2, 2)] do
    match ← Credential.load? n with
    | some r =>
      check s!"a format {f} record is refused under 3" (r.formatRefusal? 3).isSome
      check s!"but not by default" (r.formatRefusal? 0).isNone
    | none => check s!"the format {f} record is there" false
  check "a format 3 record is not refused"
    ({ r with name := "x" }.formatRefusal? 3).isNone
  check "nor a declared credential, which has no format"
    ({ r with format := 1, secretFile := some "/run/secret" }.formatRefusal? 3).isNone

  group "older credential records are migrated"
  let (done, _) ← Credential.migrate
  check "migrate rewrites both" (done.contains v1 && done.contains v2)
  for (n, secret) in [(v1, "refresh-v1"), (v2, "refresh-v2")] do
    match ← Credential.load? n with
    | some r =>
      checkEq s!"{n} is format 3 afterwards" r.format 3
      checkEq s!"{n} keeps when it was installed" r.created 1700000000
      let plain ← try pure (some (← Credential.unlock r)) catch _ => pure none
      check s!"{n} decrypts to the same secret"
        ((plain.map (Bytes.toStringLossy ·.reveal)) == some secret)
    | none => check s!"{n} is there" false
  let (again, _) ← Credential.migrate
  check "a second migrate has nothing to do" (!again.contains v1 && !again.contains v2)
  for n in [name, v1, v2] do let _ ← Credential.remove n

  group "the daemon's own calls go over https"
  let target (url : String) (plain := false) :=
    match Net.fetchTarget? url plain with
    | .ok (scheme, _, host, port, path) => some (scheme, host, port, path)
    | .error _ => none
  checkEq "an https URL" (target "https://oauth.example.org/token")
    (some ("https", "oauth.example.org", 443, "/token"))
  checkEq "with a port" (target "https://localhost:8443/app") (some ("https", "localhost", 8443, "/app"))
  checkEq "an IPv6 literal" (target "https://[::1]:8443/x") (some ("https", "::1", 8443, "/x"))
  checkEq "plain http is refused" (target "http://oauth.example.org/token") none
  checkEq "even to the loopback, unless allowed" (target "http://127.0.0.1:9000/token") none
  checkEq "allowed, to the loopback" (target "http://127.0.0.1:9000/token" (plain := true))
    (some ("http", "127.0.0.1", 9000, "/token"))
  checkEq "but never elsewhere" (target "http://oauth.example.org/token" (plain := true)) none
  checkEq "a URL with no scheme is refused" (target "oauth.example.org/token") none
  checkEq "a port out of range is refused" (target "https://example.org:70000/") none
  checkEq "a port that is not a number is refused" (target "https://example.org:44x/") none
  checkEq "credentials in the authority are refused" (target "https://a@example.org/") none
  checkEq "a space in the path is refused" (target "https://example.org/a b") none
  checkEq "and a CR or LF"
    (target "https://example.org/a\r\nx-injected: 1") none
  checkEq "and a tab" (target "https://example.org/a\tb") none

  group "what kleis writes is held to what it reads"
  let req : Http.Request := { method := "GET", target := "/", version := "HTTP/1.1",
                              headers := #[("host", "example.org")], framing := .empty }
  let writes (r : Http.Request) : Bool := (Http.writeRequest r).toOption.isSome
  check "a plain request is written" (writes req)
  check "a tab or obs-text in a value is too"
    (writes { req with headers := #[("x-a", "a\tb é")] })
  for (what, v) in [("a CR LF", "a\r\nx-injected: 1"), ("a bare LF", "a\nb"),
                    ("a NUL", "a\x00"), ("a DEL", "a\x7f")] do
    check s!"a value with {what} is not"
      (!writes { req with headers := #[("authorization", s!"Bearer {v}")] })
  check "nor a field name that is not a token" (!writes { req with headers := #[("a b", "c")] })
  check "nor a target with a space" (!writes { req with target := "/a b" })
  check "or a line break" (!writes { req with target := "/a\r\nGET /b" })
  check "nor an empty one" (!writes { req with target := "" })
  check "nor a method that is not a token" (!writes { req with method := "GET /x" })
  check "the check names the field"
    (match Http.headersError? #[("x-secret", "a\nb")] with
     | some e => (e.splitOn "x-secret").length > 1
     | none => false)

  group "an exec credential's standard error stays out of errors"
  let secretPath := (← Dirs.data) / "test-exec-material"
  Store.writeSecret secretPath (Bytes.ofString "material")
  let execRecord : Credential.Record := {
    name := "test/exec", service := "demo", provider := "exec"
    config := .obj [("command", .str "sh"),
                    ("args", .arr [.str "-c", .str "cat >&2; echo stderr-text >&2; exit 3"])]
    created := 0, nonce := "", ciphertext := "", secretFile := some secretPath.toString }
  let cache ← Credential.Cache.create
  let ctx ← Net.Tls.mkClientContext ""
  let message ← try
      let _ ← Credential.resolve cache ctx execRecord (.obj [])
      pure ""
    catch e => pure (toString e)
  check "a failing command is an error" (!message.isEmpty)
  check "naming its status" ((message.splitOn "status 3").length == 2) message
  check "but not what it wrote to standard error"
    ((message.splitOn "stderr-text").length == 1 && (message.splitOn "material").length == 1)
    message

  group "a TLS client session needs its host"
  let noHost ← try let _ ← Net.Tls.mkSession ctx false ""; pure false catch _ => pure true
  check "an empty host is refused" noHost
  let named ← try let _ ← Net.Tls.mkSession ctx false "example.org"; pure true catch _ => pure false
  check "a named one is not" named

  group "a TOML key is set once"
  let dup (src : String) : Bool := match Toml.parse src with | .error _ => true | .ok _ => false
  check "a key set twice is refused" (dup "a = 1\na = 2\n")
  check "in a table too" (dup "[t]\nprovider = \"static\"\nprovider = \"exec\"\n")
  check "and through a dotted key" (dup "t.a = 1\n[t]\na = 2\n")
  check "and in an inline table" (dup "t = { a = 1, a = 2 }\n")
  check "a key in two tables is fine" (!dup "[a]\nk = 1\n[b]\nk = 2\n")
  check "so is one in each element of an array of tables" (!dup "[[r]]\nk = 1\n[[r]]\nk = 2\n")
  check "a table header repeated is refused" (dup "[a]\nk = 1\n[b]\n[a]\nj = 2\n")
  check "even an empty one" (dup "[a]\n[a]\n")
  check "and a nested one" (dup "[a.b]\nk = 1\n[a.b]\nj = 2\n")
  check "a table after one of its subtables is fine" (!dup "[a.b]\nk = 1\n[a]\nj = 2\n")
  check "as is the same subtable in each element of an array of tables"
    (!dup "[[r]]\n[r.s]\nk = 1\n[[r]]\n[r.s]\nk = 2\n")
  check "but not twice in one element" (dup "[[r]]\n[r.s]\nk = 1\n[r.s]\nk = 2\n")
  checkEq "dotted keys in an inline table share their table"
    ((Toml.parse "t = { a.b = 1, a.c = 2 }\n").toOption.map Json.render)
    (some "{\"t\": {\"a\": {\"b\": 1, \"c\": 2}}}")

  group "the listen address"
  let listen (s : String) := (Kleis.parseListen s).toOption
  checkEq "host and port" (listen "127.0.0.1:9000") (some ("127.0.0.1", 9000))
  checkEq "a bare host" (listen "127.0.0.1") (some ("127.0.0.1", 8080))
  checkEq "an IPv6 address" (listen "[::1]:9000") (some ("::1", 9000))
  checkEq "an IPv6 address without a port" (listen "[::1]") (some ("::1", 8080))
  checkEq "a port out of range is refused" (listen "127.0.0.1:65536") none
  checkEq "so is one that is not a number" (listen "127.0.0.1:80a") none
  checkEq "or is empty" (listen "127.0.0.1:") none
  checkEq "or is signed" (listen "127.0.0.1:+80") none
  checkEq "an unbracketed IPv6 address is refused" (listen "::1:9000") none
  check "and a configuration with a bad port does not load"
    (match Config.ofToml "listen = \"127.0.0.1:99999\"\n" with | .error _ => true | .ok _ => false)

  group "addresses a blind tunnel is kept from"
  for a in ["192.0.0.8", "198.18.0.1", "198.19.255.254", "64:ff9b::a00:1", "64:ff9b::808:808",
            "2002:7f00:1::1", "::127.0.0.1", "::ffff:10.0.0.1", "127.0.0.1", "169.254.169.254",
            "fd00::1", "::1",
            "::ffff:0:a00:1", "::ffff:0:808:808", "64:ff9b:1::1", "64:ff9b:1:ffff::1",
            "2001::1", "2001:0:4136:e378:8000:63bf:3fff:fdd2", "2001:db8::1",
            "192.0.2.1", "198.51.100.7", "203.0.113.255"] do
    check s!"{a} is internal" ((addr a).map Net.Tcp.isInternal == some true)
  for a in ["8.8.8.8", "192.0.1.1", "198.20.0.1", "198.17.0.1", "2001:4860::8888",
            "2606:4700::1111", "::ffff:8.8.8.8", "64:ff9b:2::1", "192.0.3.1", "198.51.101.1",
            "203.0.114.1", "2001:1::1"] do
    check s!"{a} is not" ((addr a).map Net.Tcp.isInternal == some false)

  group "the connection cap"
  let slots ← Proxy.Slots.create 2
  let a ← slots.take
  let b ← slots.take
  let c ← slots.take
  check "two connections are served" (a && b)
  check "a third is not" (!c)
  slots.release
  check "until one ends" (← slots.take)
  let cap (src : String) := (Config.ofToml src).toOption.map (·.maxConnections)
  checkEq "the cap is read" (cap "[limits]\nmax_connections = 7\n") (some 7)
  checkEq "a cap of none is a configuration error" (cap "[limits]\nmax_connections = 0\n") none
  checkEq "as is a negative one" (cap "[limits]\nmax_connections = -1\n") none

  group "a public file is written without following what is in the way"
  let dir := (← Dirs.data) / "test-write-public"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  let victim := dir / "victim"
  IO.FS.writeFile victim "untouched"
  -- What the old fixed temporary name would have written through.
  let _ ← IO.Process.run { cmd := "ln", args := #["-s", victim.toString, (dir / "ca.crt.tmp").toString] }
  Store.writePublic (dir / "ca.crt") "certificate"
  checkEq "the file is written" (← IO.FS.readFile (dir / "ca.crt")) "certificate"
  checkEq "a symlink at the old temporary name is not followed" (← IO.FS.readFile victim) "untouched"
  let mode ← IO.Process.run { cmd := "stat", args := #["-c", "%a", (dir / "ca.crt").toString] }
  checkEq "and it is readable by everyone" (Str.trim mode) "644"
  IO.FS.removeDirAll dir

  group "the approval page shows what cannot be seen"
  for c in [' ', ' ', ' ', ' ', ' ', ' ', '　'] do
    check s!"{Approval.codePoint c} is flagged" (Approval.hiddenChar c)
  check "an ordinary space is not" (!Approval.hiddenChar ' ')
  let req : Model.Request := {
    method := "POST", scheme := "http", host := "mail.example.org", port := 80, path := "/send"
    segments := #["send"], query := #[], headers := #[]
    bodyPrefix := ByteArray.empty, bodyComplete := true, bodySize := none }
  let shown : Approval.Held := { (default : Approval.Held) with request := req }
  check "the scheme is shown"
    (shown.summary.any fun l => l.label == "scheme" && l.entries == ["http"])

  group "a final held record keeps no token"
  let held : Approval.Held := { (default : Approval.Held) with token := "the-token" }
  let stored (s : Approval.Status) : String :=
    match Approval.Held.ofJson ({ held with status := s }.toJson) with
    | .ok h => h.token
    | .error _ => "unreadable"
  checkEq "pending keeps it" (stored .pending) "the-token"
  checkEq "approved keeps it" (stored .approved) "the-token"
  for s in [Approval.Status.executed, .failed, .denied, .withdrawn, .expired] do
    checkEq s!"{s.name} does not" (stored s) ""

end KleisTests
