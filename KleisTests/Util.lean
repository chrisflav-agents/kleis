import KleisTests.Harness

/-! # Utilities, JSON and TOML -/

namespace KleisTests

open Kleis LeanBiscuit

def utilTests : IO Unit := do
  group "util"
  checkEq "percent decode" (Str.percentDecode "a%2Fb%20c") "a/b c"
  checkEq "percent decode keeps a bad escape" (Str.percentDecode "100%") "100%"
  checkEq "plus is a space only in a query" (Str.percentDecode "a+b" true) "a b"
  checkEq "path segments drop empties" (Str.pathSegments "//a//b/").toList ["a", "b"]
  checkEq "query parsing" (Str.parseQuery "/x?a=1&b=&c").toList
    [("a", "1"), ("b", ""), ("c", "")]
  checkEq "strip suffix" (Str.stripSuffix "kleis.git" ".git") "kleis"
  checkEq "strip suffix leaves a non-match" (Str.stripSuffix "kleis" ".git") "kleis"
  checkEq "hex round trip" (Str.ofHex? (Str.toHex 48879)) (some 48879)

  group "bytes"
  let b := Bytes.ofString "hello world"
  checkEq "index of" (Kleis.Bytes.indexOf? b (Bytes.ofString "wor")) (some 6)
  checkEq "index of absent" (Kleis.Bytes.indexOf? b (Bytes.ofString "zzz")) none
  checkEq "trim" (Kleis.Bytes.toStringLossy (Kleis.Bytes.trim (Bytes.ofString "  x \r\n"))) "x"

  group "base64"
  checkEq "encode" (Kleis.Base64.encode (Bytes.ofString "any carnal pleasure.")) "YW55IGNhcm5hbCBwbGVhc3VyZS4="
  checkEq "decode round trip"
    ((Kleis.Base64.decode? (Kleis.Base64.encode (Bytes.ofString "hi?"))).map Kleis.Bytes.toStringLossy)
    (some "hi?")
  -- RFC 4648 §10: every amount of padding.
  for (plain, coded) in [("", ""), ("f", "Zg=="), ("fo", "Zm8="), ("foo", "Zm9v"),
      ("foob", "Zm9vYg=="), ("fooba", "Zm9vYmE="), ("foobar", "Zm9vYmFy")] do
    checkEq s!"encode {plain.quote}" (Kleis.Base64.encode (Bytes.ofString plain)) coded
    checkEq s!"decode {coded.quote}" ((Kleis.Base64.decode? coded).map Kleis.Bytes.toStringLossy)
      (some plain)
  checkEq "decode without padding" ((Kleis.Base64.decode? "Zm9vYg").map Kleis.Bytes.toStringLossy)
    (some "foob")
  checkEq "decode across whitespace"
    ((Kleis.Base64.decode? "Zm9v\r\nYm Fy\n").map Kleis.Bytes.toStringLossy) (some "foobar")
  for bad in ["Zm9v!", "Z", "Zm9vY", "Zm9v\tYmFy", "Zm9é", "Zm-_"] do
    check s!"{bad.quote} is not base64" (Kleis.Base64.decode? bad).isNone
  let every := ByteArray.mk ((List.range 256).map UInt8.ofNat).toArray
  check "every byte round trips" ((Kleis.Base64.decode? (Kleis.Base64.encode every)) == some every)
  for n in [0:7] do
    let b := every.extract 250 (250 + n)
    check s!"{n} bytes round trip" ((Kleis.Base64.decode? (Kleis.Base64.encode b)) == some b)
    check s!"{n} bytes round trip as base64url"
      ((Kleis.Base64.decodeUrl? (Kleis.Base64.encodeUrl b)) == some b)
  checkEq "base64url uses - and _, unpadded" (Kleis.Base64.encodeUrl (ByteArray.mk #[0xfb, 0xff]))
    "-_8"
  checkEq "the standard alphabet + and /, padded" (Kleis.Base64.encode (ByteArray.mk #[0xfb, 0xff]))
    "+/8="
  check "base64url refuses + and /" (Kleis.Base64.decodeUrl? "+/8").isNone
  -- The size is read at run time, so that the compiler cannot do the work instead.
  let big := ByteArray.mk ((Array.range (8 * 1024 * 1024 + (← IO.monoNanosNow) % 2)).map
    fun i => UInt8.ofNat (i * 7 + i / 256))
  checkTimed "8 MiB are encoded and decoded back in time" 2000 do
    IO.lazyPure fun _ => Kleis.Base64.decode? (Kleis.Base64.encode big) == some big

  group "json"
  match Json.parse "{\"a\": [1, 2, {\"b\": null}], \"c\": true}" with
  | .error e => check "parse an object" false e
  | .ok j =>
    check "parse an object" true
    checkEq "nested lookup" ((j.field? "c").bind Json.asBool?) (some true)
    checkEq "array length" ((j.field? "a").bind Json.asArray? |>.map (·.length)) (some 3)
  checkEq "escapes survive a round trip"
    ((Json.parse (Json.render (.str "a\"b\nc"))).toOption.bind Json.asString?)
    (some "a\"b\nc")
  check "trailing input is refused" (Json.parse "{} x").toOption.isNone
  let long := String.ofList (List.replicate (8 * 1024 * 1024) 'a') ++ "\"\\\n\u0001é"
  checkTimed "a string of 8 MiB is rendered and read back in time" 2000 do
    IO.lazyPure fun _ => (Json.parse (Json.render (.obj [("a", .num "1"), ("s", .str long)]))).toOption.bind
      (·.str? "s") == some long
  check "an unterminated object is refused" (Json.parse "{\"a\": 1").toOption.isNone

  group "toml"
  let src := "name = \"github\"\n\
    hosts = [\"a.com\", \"b.com\"]\n\
    datalog = '''\nline one\nline two\n'''\n\
    [credential]\nprovider = \"static\"\n\
    [[route]]\nmatch = \"GET a.com /x\"\n\
    [[route]]\nmatch = \"PUT a.com /y\"\n"
  match Toml.parse src with
  | .error e => check "parse a manifest shape" false e
  | .ok j =>
    check "parse a manifest shape" true
    checkEq "top level string" (j.str? "name") (some "github")
    checkEq "array of strings" ((j.arr? "hosts").filterMap Json.asString?) ["a.com", "b.com"]
    checkEq "multi-line string" (j.str? "datalog") (some "line one\nline two\n")
    checkEq "nested table" (((j.field? "credential").getD (.obj [])).str? "provider")
      (some "static")
    checkEq "array of tables" (j.arr? "route").length 2
    checkEq "second table" (((j.arr? "route")[1]!).str? "match") (some "PUT a.com /y")


def providerTests : IO Unit := do
  group "credential providers"
  let one := Json.obj [("app_id", .num "1"), ("owner", .str "acme")]
  let per := Json.obj [("app_id", .num "1"), ("owner", .str "acme"), ("per_owner", .bool true)]
  checkEq "an App names one owner by default" (Credential.installationOwner one (some "beta"))
    (some "acme")
  checkEq "per_owner looks up the request's owner" (Credential.installationOwner per (some "beta"))
    (some "beta")
  checkEq "and the configured one for a request about no repository"
    (Credential.installationOwner per none) (some "acme")
  checkEq "an empty owner is no owner" (Credential.installationOwner per (some "")) (some "acme")
  checkEq "without an owner there is nothing to look up on"
    (Credential.installationOwner (Json.obj [("per_owner", .bool true)]) none) none
  checkEq "owners differing only in case share a cache entry"
    (Credential.cacheKey "app" (.obj []) (some "ACME")) (Credential.cacheKey "app" (.obj []) (some "acme"))
  check "and different owners do not"
    (Credential.cacheKey "app" (.obj []) (some "acme") != Credential.cacheKey "app" (.obj []) (some "beta"))
  checkEq "a credential minted for no owner keeps its old key"
    (Credential.cacheKey "app" (.obj [])) "app\n{}"
  checkEq "a name GitHub could not have is not an owner"
    (Credential.installationOwner per (some "a/b")) (some "acme")
  checkEq "nor is one with a dot" (Credential.installationOwner per (some "..")) (some "acme")
  let fixed := Json.obj [("installation_id", .num "7"), ("owner", .str "acme"), ("per_owner", .bool true)]
  check "an installation_id fixes the installation, per_owner or not" (!Credential.perOwner fixed)
  checkEq "a narrowing keeps what it said without per_owner"
    (Credential.narrowRepositories false (some "x") ["kleis"]).toOption (some (some ["kleis"]))
  check "per_owner refuses a bare repository name"
    (Credential.narrowRepositories true (some "acme") ["kleis"] matches .error _)
  checkEq "and keeps the minting owner's own"
    (Credential.narrowRepositories true (some "Acme") ["acme/a", "beta/b"]).toOption (some (some ["a"]))
  checkEq "and has nothing to mint where none is that owner's"
    (Credential.narrowRepositories true (some "gamma") ["acme/a"]).toOption (some none)

def auditTests : IO Unit := do
  group "audit log"
  Store.mkdir (← Dirs.data)
  let path := (← Dirs.data) / "last-line.test"
  let last (text : String) (chunk : USize) : IO (Option String) := do
    IO.FS.writeFile path text
    Store.lastLine? path chunk
  if ← path.pathExists then IO.FS.removeFile path
  checkEq "a file that does not exist has no last line" (← Store.lastLine? path) none
  for (name, text, expected) in [
      ("an empty file has none", "", none),
      ("nor has one of blank lines", "\n \t\r\n\n", none),
      ("the last of several lines", "one\ntwo\nthree\n", some "three"),
      ("blank lines after it are skipped", "one\ntwo\n\n  \n", some "two"),
      ("a line without its newline counts", "one\ntwo", some "two"),
      ("characters of several bytes survive", "é\n→ größer\n", some "→ größer")] do
    -- Every way a chunk can fall across the lines, and all of it in one.
    for chunk in [1, 2, 3, 5, 1048576] do
      checkEq s!"{name} (chunks of {chunk})" (← last text chunk) expected
  IO.FS.removeFile path

  -- A daemon that starts on an existing log goes on with its chain.  In a home of its own, so
  -- that an existing log is left alone.
  let home ← Dirs.override.get
  let own := (← Dirs.data) / "audit-test-home"
  if ← own.pathExists then IO.FS.removeDirAll own
  Dirs.useHome own
  try
    let record (i : Nat) : AuditRecord :=
      { (default : AuditRecord) with time := i, requestId := s!"r{i}", url := s!"https://example.org/{i}" }
    for i in [0:3] do (← AuditLog.create).append (record i)
    checkEq "records of successive daemons form one chain" (← auditVerify) (3, none)
  finally
    Dirs.override.set home
  IO.FS.removeDirAll own

end KleisTests
