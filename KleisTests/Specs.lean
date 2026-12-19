import KleisTests.Orchestra

/-! # Specs, narrowings, cards and setup

The shipped extensions under `extensions/`, with accounts made up for the test, and specs
compiled against them — decided through the same selection and authorizer the proxy uses. -/

namespace KleisTests

open Kleis LeanBiscuit
open LeanBiscuit.Token (Biscuit AuthorizerBuilder Authorizer)

/-- An extension from the repository, its manifest claiming these hosts if they are dynamic. -/
private def shipped (name : String) (hosts : List String) :
    IO (Service.Extension × Service.Manifest) := do
  let dir := System.FilePath.mk "extensions" / name
  let e ← match Service.Extension.ofToml (← IO.FS.readFile (dir / "extension.toml"))
      (← IO.FS.readFile (dir / "manifest.toml")) dir with
    | .ok e => pure e
    | .error err => throw (IO.userError s!"{name}: {err}")
  let m ← match e.manifest hosts with
    | .ok m => pure m
    | .error err => throw (IO.userError s!"{name}: {err}")
  match e.check m with
  | .ok () => pure (e, m)
  | .error err => throw (IO.userError s!"{name}: {err}")

private def account (name service : String) (hosts : List String := []) : Credential.Record :=
  { name, service, provider := "static", config := .obj [], created := 0, nonce := ""
    ciphertext := "", secretFile := some "/dev/null", hosts }

private def secretary : String := "
spec secretary
  description \"Reads and files Christian's mail and keeps his calendar.\"
  max_ttl 24h

  account mail/christian
    allow read, flag, move, attach
    allow send where recipient all ends_with \"@merten.dev\"

  account caldav/christian
    allow read
    allow write, delete where path starts_with \"calendars/christian/personal/\"
"

private def alice : String := "
spec alice
  max_ttl 8h
  # Two Zulip accounts, on two servers.
  account zulip/alice-home
    allow read, send_message
  account zulip/alice-work
    allow read
"

/-- A registry of the shipped extensions, these accounts, and these specs. -/
def registryWith (specs : List String) (grants : List String := []) :
    IO Service.Registry := do
  let credentials : Array Credential.Record := #[
    account "mail/christian" "mail",
    account "caldav/christian" "caldav" ["dav.example.org"],
    account "zulip/alice-home" "zulip" ["zulip.home.example"],
    account "zulip/alice-work" "zulip" ["chat.work.example"]]
  let exts ← [("mail", []), ("caldav", ["dav.example.org"]),
              ("zulip", ["zulip.home.example", "chat.work.example"])].mapM fun (n, h) => shipped n h
  let grantFiles ← grants.mapM fun src => match Policy.Grant.ofToml src with
    | .ok g => pure g
    | .error e => throw (IO.userError e)
  let env : Spec.Env := { extensions := exts, credentials, grants := grantFiles.toArray }
  let compiled ← specs.mapM fun src => match Spec.load src env with
    | .ok s => pure s
    | .error e => throw (IO.userError e)
  pure { manifests := (exts.map (·.2)).toArray
         grants := grantFiles.toArray ++ (compiled.flatMap fun s => s.accounts.map (·.grant)).toArray
         extensions := (exts.map (·.1)).toArray
         specs := compiled.toArray }

def specToken (specs : List String) (grants : List String := [])
    (checks : List Builder.Check := []) : Except String Biscuit := do
  let (t, _) ← Token.issue (fixedKey 7)
    { grants, specs, bearer := "test", lifetime := 3600, extraChecks := checks }
    1700000000 (fixedKey 9)
  pure t

/-- Does a token still hold where there is no request at all — the daemon's own endpoints,
a passthrough tunnel? The same evaluation as `Proxy.tokenHolds`. -/
private def holdsWithoutRequest (token : Biscuit) : Bool :=
  let builder : AuthorizerBuilder := {
    facts := [⟨⟨"time", [.date 1700000100]⟩⟩]
    rules := [], checks := [], scopes := []
    policies := [{ queries := [{ head := ⟨"query", []⟩, body := [], expressions := [], scopes := [] }],
                   kind := .allow }]
    externs := Policy.standard, limits := {} }
  match Authorizer.build builder token with
  | .error _ => false
  | .ok a => (Authorizer.authorizeWithState a).1 |>.isOk

/-- Does a token hold against these facts alone?  How a narrowing is seen to refuse a
request, apart from any grant. -/
private def holdsWith (facts : List Builder.Fact) (token : Biscuit) : Bool :=
  let builder : AuthorizerBuilder := {
    facts := ⟨⟨"time", [.date 1700000100]⟩⟩ :: facts
    rules := [], checks := [], scopes := []
    policies := [{ queries := [{ head := ⟨"query", []⟩, body := [], expressions := [], scopes := [] }],
                   kind := .allow }]
    externs := Policy.standard, limits := {} }
  match Authorizer.build builder token with
  | .error _ => false
  | .ok a => (Authorizer.authorizeWithState a).1 |>.isOk

private def compileErr (src : String) : IO (Option String) := do
  let credentials : Array Credential.Record := #[
    account "mail/christian" "mail", account "zulip/nohosts" "zulip"]
  let exts ← [("mail", []), ("zulip", [])].mapM fun (n, h) => shipped n h
  pure <| match Spec.load src { extensions := exts, credentials, grants := #[] } with
    | .ok _ => none
    | .error e => some e

/-- The facts a manifest's routes emit for a request, printed. -/
private def routeFacts (m : Service.Manifest) (method host path : String) : List String :=
  let request : Model.Request := {
    method, scheme := "https", host, port := 443
    path := Str.pathOnly path, segments := Str.pathSegments path, query := Str.parseQuery path
    headers := #[("host", host)], bodyPrefix := ByteArray.empty, bodyComplete := true
    bodySize := some 0 }
  (m.routes.flatMap fun rt => (rt.apply request none).getD []).map (Builder.Predicate.print ·.predicate)

/-- The orchestra example's review specs, against the shipped GitHub and diff-reviewer
extensions, with the accounts they name made up. -/
private def reviewRegistry : IO Service.Registry := do
  let credentials : Array Credential.Record := #[
    account "diff-reviewer/agent" "diff-reviewer" ["reviews.example"],
    account "diff-reviewer/proposer" "diff-reviewer" ["reviews.example"],
    account "github/orchestra-app" "github", account "github/orchestra-pat" "github",
    account "github/chrisflav" "github"]
  let exts ← [("github", []), ("diff-reviewer", ["reviews.example"])].mapM fun (n, h) => shipped n h
  let grant ← match Policy.Grant.ofToml
      (← IO.FS.readFile "examples/orchestra/grants/orchestra-reviewer-github.toml") with
    | .ok g => pure g
    | .error e => throw (IO.userError e)
  let env : Spec.Env := { extensions := exts, credentials, grants := #[grant] }
  let compiled ← ["reviewer", "rubric-proposer", "diff-reviewer-poster"].mapM fun n => do
    match Spec.load (← IO.FS.readFile s!"examples/orchestra/specs/{n}.kleis") env with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"{n}: {e}")
  pure { manifests := (exts.map (·.2)).toArray
         grants := #[grant] ++ (compiled.flatMap fun s => s.accounts.map (·.grant)).toArray
         extensions := (exts.map (·.1)).toArray
         specs := compiled.toArray }

/-- A task token from a spec, as `/.kleis/v1/derive` writes it: the task's facts in the
authority block. -/
private def taskToken (spec : String) (facts : List String)
    (issuedBy : Option String := some "orchestra") (checks : List Builder.Check := []) :
    Except String Biscuit := do
  let facts ← facts.mapM Token.factOfSource
  let (t, _) ← Token.issue (fixedKey 7)
    { grants := [], specs := [spec], bearer := "orchestra:t-1", lifetime := 3600, issuedBy
      extraFacts := facts, extraChecks := checks }
    1700000000 (fixedKey 9)
  pure t

/-- A review with `n` inline comments, in the shape the platform posts to GitHub: six fields
each, and a body of `size` bytes with a suggestion in it. -/
private def bigReview (n : Nat) (size : Nat := 8000) : String :=
  let comment (i : Nat) := "{\"path\":\"Mathlib/Foo/Bar" ++ toString i ++ ".lean\",\"start_line\":" ++
    toString i ++ ",\"line\":" ++ toString (i + 1) ++ ",\"side\":\"RIGHT\"," ++
    "\"start_side\":\"RIGHT\",\"body\":\"" ++ String.ofList (List.replicate size 'x') ++
    "\\n```suggestion\\nexact h\\n```\"}"
  "{\"commit_id\":\"abc\",\"event\":\"COMMENT\",\"body\":\"b\",\"comments\":[" ++
    ",".intercalate ((List.range n).map comment) ++ "]}"

/-- A submission to the platform with `n` inline comments, in the agent API's shape: seven
fields each, a body and a suggestion of `size` bytes between them. -/
private def agentReview (n : Nat) (size : Nat := 8000) : String :=
  let text (k : Nat) := String.ofList (List.replicate k 'x')
  let comment (i : Nat) := "{\"file\":\"Mathlib/Foo/Bar" ++ toString i ++ ".lean\",\"start_line\":" ++
    toString i ++ ",\"end_line\":" ++ toString (i + 1) ++ ",\"category\":\"style\"," ++
    "\"severity\":\"minor\",\"body\":\"" ++ text (size - size / 3) ++ "\",\"suggestion\":\"" ++
    text (size / 3) ++ "\"}"
  "{\"headSha\":\"abc\",\"prType\":null,\"review\":{\"decision\":\"comment\",\"body\":\"b\"," ++
    "\"comments\":[" ++ ",".intercalate ((List.range n).map comment) ++ "]}}"

/-- Whether a request was refused, and the reason says `needle`. -/
private def refusedFor (c : Except String Policy.Choice) (needle : String) : Bool :=
  match c with
  | .ok c => !c.outcome.allowed && (c.reason.splitOn needle).length > 1
  | .error _ => false

/-- Bodies built to be expensive to decide, each about `bytes` long: its name, and the body. -/
private def costlyBodies (bytes : Nat) : List (String × String) :=
  let rep (k : Nat) (t : String) : String := String.join (List.replicate k t)
  let list (unit : String) : String :=
    let k := bytes / (unit.length + 1)
    "[" ++ ",".intercalate (List.replicate k unit) ++ "]"
  [("deep arrays", rep (bytes / 2) "[" ++ rep (bytes / 2) "]"),
   ("deep objects", rep (bytes / 6) "{\"a\":" ++ "1" ++ rep (bytes / 6) "}"),
   ("empty arrays", list "[]"),
   ("empty objects", list "{}"),
   ("mixed containers", list "[{\"a\":[[]]},{}]"),
   ("scalars", list "1"),
   ("keys", "{" ++ ",".intercalate ((List.range (bytes / 10)).map fun i =>
      "\"k" ++ toString i ++ "\":1") ++ "}"),
   ("ref updates", "{\"updates\":" ++ list "{\"ref\":\"refs/heads/x\",\"create\":true,\"delete\":true}" ++ "}"),
   ("labels", "{\"labels\":" ++ list "\"x\"" ++ "}")]

/-- Bodies built to be expensive to decide that stay just within `facts` facts, so they are
read and evaluated rather than refused as truncated. -/
private def costlyWithin (facts : Nat) : List (String × String) :=
  let list (k : Nat) (unit : String) : String := "[" ++ ",".intercalate (List.replicate k unit) ++ "]"
  let n := facts - 3
  [("scalars", list n "1"),
   ("strings", list n "\"x\""),
   ("trues", list n "true"),
   ("empty arrays", list (n / 2 - 1) "[]"),
   ("keys", "{" ++ ",".intercalate ((List.range n).map fun i => "\"k" ++ toString i ++ "\":1") ++ "}"),
   ("ref updates", "{\"updates\":" ++
      list (n / 6) "{\"ref\":\"refs/heads/x\",\"create\":true,\"delete\":true}" ++ "}"),
   ("nesting 63 deep", String.join (List.replicate 63 "[") ++ "1" ++ String.join (List.replicate 63 "]"))]

/-- A narrowing to repositories, on the review job's token: what elan and lake reach through
kleis, and what would show the reviewed repository's later history. -/
private def repositoryTests : IO Unit := do
  group "a narrowing to repositories"
  let rr ← reviewRegistry
  let (_, ghm) ← shipped "github" []
  let compiled (lines : List String) : IO (List Builder.Check) :=
    match Narrow.compile rr lines with
    | .ok cs => pure cs
    | .error e => throw (IO.userError e)
  let refused (lines : List String) : Bool := (Narrow.compile rr lines).toOption.isNone
  let task := ["task_fork(\"bot\", \"proj\")", "task_upstream(\"up\", \"proj\")", "task_issue(7)"]
  let tokenWith (lines : List String) : IO Biscuit := do
    match taskToken "reviewer" task (checks := ← compiled lines) with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  let toolchains := ["github: repositories leanprover/lean4, leanprover-community/batteries"]
  let eval := ["services: diff-reviewer, github", "github: only discover, fetch, download"]
    ++ toolchains
  let tokR ← tokenWith toolchains
  let tokE ← tokenWith eval
  let oid := String.ofList (List.replicate 40 'a')
  let pkt (payload : String) : String :=
    let hex := Str.toHex (payload.utf8ByteSize + 4)
    String.ofList (List.replicate (4 - hex.length) '0') ++ hex ++ payload
  let fetchBody := pkt s!"want {oid}\n" ++ "0000" ++ pkt "done\n"
  let gh (t : Biscuit) (method host path : String) (body : String := "") :=
    spentOn (choose rr t method host path body
      (if body.isEmpty then none else some "application/json"))
  let discover (t : Biscuit) (repo : String) :=
    gh t "GET" "github.com" s!"/{repo}.git/info/refs?service=git-upload-pack"
  let fetch (t : Biscuit) (repo : String) :=
    spentOn (choose rr t "POST" "github.com" s!"/{repo}.git/git-upload-pack" fetchBody
      (some "application/x-git-upload-pack-request"))
  let lean := "/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
  let anon := some "-"
  checkEq "it compiles to two rejects" (← compiled toolchains).length 2
  checkEq "a fetch the grant allows, before any narrowing"
    (fetch (← tokenWith []) "leanprover-community/mathlib4") anon
  -- The case of the evaluation: the diff-reviewer service and the toolchain's downloads.
  checkEq "the toolchain's download is allowed" (gh tokE "GET" "github.com" lean) anon
  checkEq "a dependency's ref advertisement" (discover tokE "leanprover-community/batteries") anon
  checkEq "and its fetch" (fetch tokE "leanprover-community/batteries") anon
  checkEq "and its release archive"
    (gh tokE "GET" "github.com" "/leanprover-community/batteries/releases/download/v1/b.tgz")
    anon
  checkEq "named in another case, it is the same repository"
    (fetch tokE "LeanProver-Community/Batteries") anon
  checkEq "the reviewed repository is not fetched" (fetch tokE "leanprover-community/mathlib4") none
  checkEq "nor its refs advertised" (discover tokE "leanprover-community/mathlib4") none
  checkEq "nor in another case" (fetch tokE "LeanProver-Community/Mathlib4") none
  checkEq "nor its archive downloaded"
    (gh tokE "GET" "github.com" "/leanprover-community/mathlib4/archive/refs/heads/master.tar.gz")
    none
  checkEq "nor its tarball from codeload"
    (gh tokE "GET" "codeload.github.com" "/leanprover-community/mathlib4/tar.gz/refs/heads/master")
    none
  checkEq "nor a release of it"
    (gh tokE "GET" "github.com" "/leanprover-community/mathlib4/releases/download/v1/m.tar.gz") none
  checkEq "a name that only begins as a listed one is another"
    (fetch tokE "leanprover-community/batteries2") none
  -- In production `Model.Request.ofWire` refuses a path with a control character before any
  -- of this; `choose` builds the request directly, so the narrowing is seen to refuse it too.
  checkEq "and so is one with more after a line break"
    (gh tokE "GET" "github.com" "/leanprover/lean4%0Ax/releases/download/v1/x.tar.zst") none
  checkEq "an API read of a listed repository is refused by `only`"
    (gh tokE "GET" "api.github.com" "/repos/leanprover/lean4") none
  checkEq "the job still reaches the platform"
    (spentOn (choose rr tokE "GET" "reviews.example" "/api/agent/v1/repos/up/proj/pulls/7"))
    (some "diff-reviewer/agent")
  check "and the token still holds where there is no request" (holdsWithoutRequest tokE)
  -- `repositories` alone: every operation the grant allows, on the listed repositories only.
  checkEq "alone, an API read of a listed repository is allowed"
    (gh tokR "GET" "api.github.com" "/repos/leanprover/lean4/releases") anon
  checkEq "of another, not" (gh tokR "GET" "api.github.com" "/repos/leanprover-community/mathlib4")
    none
  checkEq "nor its pull requests"
    (gh tokR "GET" "api.github.com" "/repos/leanprover-community/mathlib4/pulls/1") none
  for path in ["/user", "/search/commits?q=repo:leanprover-community/mathlib4",
               "/users/someone/repos", "/rate_limit"] do
    checkEq s!"a request about no repository is refused: {path}"
      (gh tokR "GET" "api.github.com" path) none
    checkEq s!"which the grant allows without the narrowing: {path}"
      (gh (← tokenWith []) "GET" "api.github.com" path) anon
  checkEq "and so is a GraphQL query"
    (gh tokR "POST" "api.github.com" "/graphql" "{\"query\":\"query { viewer { login } }\"}") none
  check "a request about no repository says so"
    ((ghm.lacking (ghm.contribute {
        method := "GET", scheme := "https", host := "api.github.com", port := 443, path := "/user"
        segments := #["user"], query := #[], headers := #[], bodyPrefix := ByteArray.empty
        bodyComplete := true, bodySize := some 0 } none)).any
      (Builder.Predicate.print ·.predicate == "request_lacks(\"repository\")"))
  check "and one about a repository does not"
    (!(ghm.lacking (ghm.contribute {
        method := "GET", scheme := "https", host := "api.github.com", port := 443
        path := "/repos/a/b", segments := #["repos", "a", "b"], query := #[], headers := #[]
        bodyPrefix := ByteArray.empty, bodyComplete := true, bodySize := some 0 } none)).any
      (Builder.Predicate.print ·.predicate == "request_lacks(\"repository\")"))
  let svcF := Facts.fact "request_service" [.str "github"]
  let repoF (o r : String) := Facts.fact "repository" [.str o, .str r]
  check "a request about a listed repository and another is refused"
    (!holdsWith [svcF, repoF "leanprover" "lean4", repoF "leanprover-community" "mathlib4"] tokR)
  check "one about a listed repository alone is not"
    (holdsWith [svcF, repoF "leanprover" "lean4"] tokR)
  check "the reject reads it" (!holdsWith [Facts.fact "request_service" [.str "github"],
    Facts.fact "request_lacks" [.str "repository"]] tokR)
  check "but only for the service narrowed" (holdsWith [Facts.fact "request_service" [.str "mail"],
    Facts.fact "request_lacks" [.str "repository"]] tokR)
  check "a narrowing to repositories alone still holds where there is no request"
    (holdsWithoutRequest tokR)
  -- Narrowings accumulate: a later line cannot widen an earlier one.
  let tokBoth ← tokenWith ["github: repositories leanprover/lean4", "github: repositories a/b"]
  checkEq "two lists are their intersection" (gh tokBoth "GET" "github.com" lean) none
  checkEq "another service in `services:` is refused"
    (gh (← tokenWith ["services: diff-reviewer"]) "GET" "github.com" lean) none
  for bad in ["github: repositories", "github: repositories ,", "github: repositories lean4",
              "github: repositories a/b/c", "github: repositories -a/b", "github: repositories a/.",
              "github: repositories a/b.git", "github: repositories a b/c",
              "github: repositories a/b\")", "fax: repositories a/b"] do
    check s!"refused: {bad}" (refused [bad])
  let reg ← registryWith [secretary]
  check "refused for a service that says of no request what repository it is about"
    (Narrow.compile reg ["mail: repositories a/b"]).toOption.isNone
  check "accepted for another that does" (!refused ["diff-reviewer: repositories up/proj"])
  -- A manifest the second reject could not be enforced on is refused, not narrowed in name.
  -- `none` if the manifest does not load, so that a refusal is not a typo in the test.
  let forgeCompiles (emit : String) (extra : String := "") : Option Bool :=
    let src := "name = \"forge\"\nhosts = [\"forge.example\"]\n" ++ extra ++
      "\n[credential]\nprovider = \"static\"\n" ++
      "[[route]]\nmatch = \"GET forge.example /{owner}/{repo}/{n:int}/{rest*}\"\n" ++
      "capture = { b = \"body:x\", h = \"header:x-h\" }\n" ++
      "emit = ['operation(\"read\")', " ++ emit ++ "]\n"
    match Service.Manifest.ofToml src with
    | .ok m =>
      some (Narrow.compile { manifests := #[m], grants := #[] } ["forge: repositories a/b"]).isOk
    | .error _ => none
  let pair := "'repository($owner, $repo)'"
  checkEq "a forge emitting `repository(owner, repo)` may be narrowed" (forgeCompiles pair)
    (some true)
  checkEq "and of a string header and the rest of the path"
    (forgeCompiles "'repository($h, $rest)'") (some true)
  for (why, emit, extra) in [
      ("one emitting `repository` of one term", "'repository($owner)'", ""),
      ("one emitting it of an integer", "'repository($owner, $n)'", ""),
      ("one emitting it of a body field, which may be any type", "'repository($owner, $b)'", ""),
      ("one also emitting one of three terms", pair ++ ", 'repository($owner, $repo, $repo)'", ""),
      ("one that does not count it among its resources", pair, "resources = [\"organization\"]"),
      ("one stating it of every request", pair, "datalog = 'repository(\"a\", \"b\");'"),
      ("one deriving it by a rule", pair,
        "datalog = 'repository($o, $r) <- request_host($o), request_path($r);'")] do
    checkEq s!"refused for {why}" (forgeCompiles emit extra) (some false)

/-- The README's spec for the Google Calendar extension: events in one calendar only. -/
private def calendarKeeper : String := "
spec calendar-keeper
  max_ttl 8h
  account google-calendar/christian
    allow list_calendars, read_settings
    allow read_events, write where calendar is \"team@group.calendar.google.com\"
"

/-- A registry of the shipped Google Calendar extension, one account, and these specs. -/
private def calendarRegistry (specs : List String) : IO Service.Registry := do
  let credentials : Array Credential.Record :=
    #[{ account "google-calendar/christian" "google-calendar" with provider := "oauth2" }]
  let exts ← [("google-calendar", [])].mapM fun (n, h) => shipped n h
  let env : Spec.Env := { extensions := exts, credentials, grants := #[] }
  let compiled ← specs.mapM fun src => match Spec.load src env with
    | .ok s => pure s
    | .error e => throw (IO.userError e)
  pure { manifests := (exts.map (·.2)).toArray
         grants := (compiled.flatMap fun s => s.accounts.map (·.grant)).toArray
         extensions := (exts.map (·.1)).toArray
         specs := compiled.toArray }

private def googleCalendarTests : IO Unit := do
  group "the google-calendar extension"
  let (_, gcm) ← shipped "google-calendar" []
  let g := "www.googleapis.com"
  let cal := "/calendar/v3/calendars/team@group.calendar.google.com"
  let about := ["calendar(\"team@group.calendar.google.com\")"]
  let ev := ["event(\"e1\")"]
  checkEq "the calendar list is list_calendars"
    (routeFacts gcm "GET" g "/calendar/v3/users/me/calendarList") ["operation(\"list_calendars\")"]
  checkEq "and one entry of it is about that calendar"
    (routeFacts gcm "GET" g "/calendar/v3/users/me/calendarList/primary")
    ["operation(\"list_calendars\")", "calendar(\"primary\")"]
  checkEq "the settings are read_settings"
    (routeFacts gcm "GET" g "/calendar/v3/users/me/settings/timezone") ["operation(\"read_settings\")"]
  checkEq "a calendar is read_events of it"
    (routeFacts gcm "GET" g cal) (["operation(\"read_events\")"] ++ about)
  checkEq "so is listing its events"
    (routeFacts gcm "GET" g s!"{cal}/events?timeMin=2031-01-01T00:00:00Z") (["operation(\"read_events\")"] ++ about)
  checkEq "and reading one"
    (routeFacts gcm "GET" g s!"{cal}/events/e1") (["operation(\"read_events\")"] ++ about ++ ev)
  checkEq "and its occurrences"
    (routeFacts gcm "GET" g s!"{cal}/events/e1/instances") (["operation(\"read_events\")"] ++ about ++ ev)
  checkEq "an id written percent-encoded is the same calendar"
    (routeFacts gcm "GET" g "/calendar/v3/calendars/team%40group.calendar.google.com/events")
    (["operation(\"read_events\")"] ++ about)
  checkEq "an insert, with a Meet link asked for, is insert_event"
    (routeFacts gcm "POST" g s!"{cal}/events?conferenceDataVersion=1") (["operation(\"insert_event\")"] ++ about)
  checkEq "so is a quick add"
    (routeFacts gcm "POST" g s!"{cal}/events/quickAdd?text=Lunch") (["operation(\"insert_event\")"] ++ about)
  checkEq "a patch is update_event"
    (routeFacts gcm "PATCH" g s!"{cal}/events/e1?conferenceDataVersion=1") (["operation(\"update_event\")"] ++ about ++ ev)
  checkEq "so is a replacement"
    (routeFacts gcm "PUT" g s!"{cal}/events/e1") (["operation(\"update_event\")"] ++ about ++ ev)
  checkEq "a delete is delete_event"
    (routeFacts gcm "DELETE" g s!"{cal}/events/e1") (["operation(\"delete_event\")"] ++ about ++ ev)
  for (m, path) in [
      -- Other Google APIs.
      ("GET", "/gmail/v1/users/me/messages"), ("POST", "/gmail/v1/users/me/messages/send"),
      ("GET", "/drive/v3/files"), ("GET", "/oauth2/v2/userinfo"), ("GET", "/"),
      ("GET", "/discovery/v1/apis/calendar/v3/rest"), ("POST", "/batch/calendar/v3"),
      -- Calendars themselves, and what reaches beyond the calendar in the path.
      ("POST", "/calendar/v3/calendars"), ("DELETE", cal), ("PUT", cal), ("PATCH", cal),
      ("POST", s!"{cal}/clear"), ("GET", s!"{cal}/acl"), ("POST", s!"{cal}/acl"),
      ("POST", "/calendar/v3/users/me/calendarList"), ("DELETE", "/calendar/v3/users/me/calendarList/x"),
      ("POST", s!"{cal}/events/e1/move?destination=other"), ("POST", s!"{cal}/events/import"),
      ("POST", s!"{cal}/events/watch"), ("POST", "/calendar/v3/channels/stop"),
      ("POST", "/calendar/v3/freeBusy"), ("GET", "/calendar/v3/colors"),
      ("POST", s!"{cal}/events/e1"), ("DELETE", s!"{cal}/events"), ("GET", s!"{cal}/events/e1/more")] do
    checkEq s!"{m} {path} is matched by nothing" (routeFacts gcm m g path) []

  group "events in one Google calendar"
  let reg ← calendarRegistry [calendarKeeper]
  let tok ← match specToken ["calendar-keeper"] with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  let acct := some "google-calendar/christian"
  let meet := "{\"summary\": \"Sync\", \"start\": {\"dateTime\": \"2031-03-04T10:00:00+01:00\"}, " ++
    "\"end\": {\"dateTime\": \"2031-03-04T11:00:00+01:00\"}, \"conferenceData\": {\"createRequest\": " ++
    "{\"requestId\": \"r-1\", \"conferenceSolutionKey\": {\"type\": \"hangoutsMeet\"}}}}"
  let send (m path : String) (body : String := "") :=
    spentOn (choose reg tok m g path body (if body.isEmpty then none else some "application/json"))
  checkEq "lists its calendars" (send "GET" "/calendar/v3/users/me/calendarList") acct
  checkEq "reads its time zone" (send "GET" "/calendar/v3/users/me/settings/timezone") acct
  checkEq "reads the calendar's events" (send "GET" s!"{cal}/events?singleEvents=true") acct
  checkEq "creates an event with a Meet link in it"
    (send "POST" s!"{cal}/events?conferenceDataVersion=1&sendUpdates=all" meet) acct
  checkEq "adds a Meet link to one"
    (send "PATCH" s!"{cal}/events/e1?conferenceDataVersion=1" meet) acct
  checkEq "replaces one" (send "PUT" s!"{cal}/events/e1" meet) acct
  checkEq "deletes one" (send "DELETE" s!"{cal}/events/e1") acct
  checkEq "however the id is written"
    (send "DELETE" "/calendar/v3/calendars/team%40group.calendar.google.com/events/e1") acct
  let other := "/calendar/v3/calendars/other@group.calendar.google.com"
  checkEq "does not read another calendar" (send "GET" s!"{other}/events") none
  checkEq "nor the account's own" (send "GET" "/calendar/v3/calendars/primary/events") none
  checkEq "creates nothing in another" (send "POST" s!"{other}/events?conferenceDataVersion=1" meet) none
  checkEq "changes nothing there" (send "PATCH" s!"{other}/events/e1" meet) none
  checkEq "deletes nothing there" (send "DELETE" s!"{other}/events/e1") none
  checkEq "nor in its own" (send "DELETE" "/calendar/v3/calendars/primary/events/e1") none
  checkEq "moves no event out of the calendar" (send "POST" s!"{cal}/events/e1/move?destination=x") none
  checkEq "deletes not the calendar itself" (send "DELETE" cal) none
  checkEq "shares it with nobody"
    (send "POST" s!"{cal}/acl" "{\"role\": \"owner\", \"scope\": {\"type\": \"user\", \"value\": \"x@example.org\"}}") none
  checkEq "watches nothing"
    (send "POST" s!"{cal}/events/watch" "{\"id\": \"c\", \"type\": \"web_hook\", \"address\": \"https://x.example\"}") none
  checkEq "reads no mail" (send "GET" "/gmail/v1/users/me/messages") none
  checkEq "sends none" (send "POST" "/gmail/v1/users/me/messages/send" "{\"raw\": \"x\"}") none
  checkEq "and reads no files" (send "GET" "/drive/v3/files") none
  checkEq "a body that is not JSON is refused, not passed unread"
    (spentOn (choose reg tok "POST" g s!"{cal}/events" "summary=x" (some "text/plain"))) none
  checkEq "nor is JSON labelled as something else"
    (spentOn (choose reg tok "POST" g s!"{cal}/events" meet (some "text/plain"))) none
  checkEq "nor a JSON array read by field number (`application/json+protobuf`)"
    (spentOn (choose reg tok "POST" g s!"{cal}/events" "[null, \"Sync\"]"
      (some "application/json+protobuf"))) none
  checkEq "nor a body without a label"
    (spentOn (choose reg tok "PATCH" g s!"{cal}/events/e1" meet)) none
  checkEq "a label's parameters are not part of it"
    (spentOn (choose reg tok "POST" g s!"{cal}/events" meet
      (some "Application/JSON; charset=UTF-8"))) acct

  group "a Google calendar narrowed to reading"
  let narrowed ← match Narrow.compile reg ["google-calendar: only read"] with
    | .ok cs => pure cs
    | .error e => throw (IO.userError e)
  let tokR ← match specToken ["calendar-keeper"] [] narrowed with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  checkEq "still reads" (spentOn (choose reg tokR "GET" g s!"{cal}/events")) acct
  checkEq "writes nothing"
    (spentOn (choose reg tokR "POST" g s!"{cal}/events" meet (some "application/json"))) none

  group "Google Calendar invitations bounded by attendee"
  let reg2 ← calendarRegistry ["
spec inviter
  max_ttl 1h
  account google-calendar/christian
    allow insert_event where calendar is \"primary\" and attendee all ends_with \"@merten.dev\"
"]
  let tokI ← match specToken ["inviter"] with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  let insert (body : String) :=
    spentOn (choose reg2 tokI "POST" g "/calendar/v3/calendars/primary/events?sendUpdates=all" body
      (some "application/json"))
  checkEq "invites within merten.dev"
    (insert "{\"summary\": \"s\", \"attendees\": [{\"email\": \"a@merten.dev\"}, {\"email\": \"b@merten.dev\"}]}") acct
  checkEq "and nobody outside it"
    (insert "{\"summary\": \"s\", \"attendees\": [{\"email\": \"a@merten.dev\"}, {\"email\": \"spy@example.org\"}]}") none

/-- The README's spec for a secretary: events in the owner's calendar, shared with the account,
invitations within one domain, and Meet spaces. -/
private def calendarSecretary : String := "
spec secretary
  max_ttl 24h
  account google-calendar/christian
    allow list_calendars, read_settings
    allow read_events, delete_event where calendar is \"christian@merten.dev\"
    allow insert_event, update_event where calendar is \"christian@merten.dev\" and attendee all ends_with \"@merten.dev\"
    allow meet
"

private def googleMeetTests : IO Unit := do
  group "the google-calendar extension's Meet spaces"
  let (_, gcm) ← shipped "google-calendar" []
  let mh := "meet.googleapis.com"
  checkEq "creating a space is create_space"
    (routeFacts gcm "POST" mh "/v2/spaces") ["operation(\"create_space\")"]
  checkEq "reading one is read_space of it"
    (routeFacts gcm "GET" mh "/v2/spaces/jQCFfuBOdN5z") ["operation(\"read_space\")", "space(\"jQCFfuBOdN5z\")"]
  checkEq "by its meeting code too"
    (routeFacts gcm "GET" mh "/v2/spaces/abc-mnop-xyz") ["operation(\"read_space\")", "space(\"abc-mnop-xyz\")"]
  checkEq "configuring one is update_space of it"
    (routeFacts gcm "PATCH" mh "/v2/spaces/jQCFfuBOdN5z?updateMask=config.artifactConfig.smartNotesConfig")
    ["operation(\"update_space\")", "space(\"jQCFfuBOdN5z\")"]
  for (m, path) in [
      ("GET", "/v2/spaces"), ("PUT", "/v2/spaces/s1"), ("DELETE", "/v2/spaces/s1"), ("POST", "/v2/spaces/s1"),
      ("POST", "/v2/spaces/s1:endActiveConference"), ("GET", "/v2/spaces/s1/x"), ("PATCH", "/v2/spaces"),
      ("GET", "/v2/conferenceRecords"), ("GET", "/v2/conferenceRecords/c1"),
      ("GET", "/v2/conferenceRecords/c1/participants"), ("GET", "/v2/conferenceRecords/c1/recordings"),
      ("GET", "/v2/conferenceRecords/c1/recordings/r1"), ("GET", "/v2/conferenceRecords/c1/transcripts"),
      ("GET", "/v2/conferenceRecords/c1/transcripts/t1/entries"), ("GET", "/v2beta/spaces/s1"),
      ("POST", "/v2beta/spaces"), ("GET", "/")] do
    checkEq s!"{m} {path} is matched by nothing" (routeFacts gcm m mh path) []
  checkEq "a meet route on the other host is matched by nothing"
    (routeFacts gcm "POST" "www.googleapis.com" "/v2/spaces") []

  group "a calendar shared with the account, by its owner's address"
  let g := "www.googleapis.com"
  let own := ["calendar(\"christian@merten.dev\")"]
  checkEq "an address is a calendar id"
    (routeFacts gcm "GET" g "/calendar/v3/calendars/christian@merten.dev/events")
    (["operation(\"read_events\")"] ++ own)
  checkEq "written percent-encoded, the same one"
    (routeFacts gcm "POST" g "/calendar/v3/calendars/christian%40merten.dev/events?sendUpdates=all")
    (["operation(\"insert_event\")"] ++ own)

  group "a secretary: the owner's calendar, invitations within a domain, Meet spaces"
  let reg ← calendarRegistry [calendarSecretary, calendarKeeper]
  let tok ← match specToken ["secretary"] with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  let acct := some "google-calendar/christian"
  let json := some "application/json"
  let send (m host path : String) (body : String := "") :=
    spentOn (choose reg tok m host path body (if body.isEmpty then none else json))
  let cal := "/calendar/v3/calendars/christian@merten.dev"
  let inviting (who : List String) : String :=
    "{\"summary\": \"Sync\", \"start\": {\"dateTime\": \"2031-03-04T10:00:00+01:00\"}, " ++
    "\"end\": {\"dateTime\": \"2031-03-04T11:00:00+01:00\"}, \"attendees\": [" ++
    ", ".intercalate (who.map fun a => s!"\{\"email\": \"{a}\"}") ++ "], " ++
    "\"conferenceData\": {\"conferenceId\": \"abc-mnop-xyz\", \"conferenceSolution\": " ++
    "{\"key\": {\"type\": \"hangoutsMeet\"}}, \"entryPoints\": [{\"entryPointType\": \"video\", " ++
    "\"uri\": \"https://meet.google.com/abc-mnop-xyz\"}]}}"
  let ours := inviting ["anna@merten.dev", "bob@merten.dev"]
  let theirs := inviting ["anna@merten.dev", "eve@example.org"]
  checkEq "reads the owner's calendar" (send "GET" g s!"{cal}/events?singleEvents=true") acct
  for su in ["all", "externalOnly", "none"] do
    checkEq s!"invites within the domain, sendUpdates={su}"
      (send "POST" g s!"{cal}/events?conferenceDataVersion=1&sendUpdates={su}" ours) acct
    checkEq s!"invites nobody outside it, sendUpdates={su}"
      (send "POST" g s!"{cal}/events?conferenceDataVersion=1&sendUpdates={su}" theirs) none
    checkEq s!"changes an event's invitations within it, sendUpdates={su}"
      (send "PATCH" g s!"{cal}/events/e1?sendUpdates={su}" ours) acct
    checkEq s!"and not to outside it, sendUpdates={su}"
      (send "PUT" g s!"{cal}/events/e1?sendUpdates={su}" theirs) none
    checkEq s!"cancels an event, sendUpdates={su}" (send "DELETE" g s!"{cal}/events/e1?sendUpdates={su}") acct
  checkEq "the owner's address percent-encoded is the same calendar"
    (send "POST" g "/calendar/v3/calendars/christian%40merten.dev/events?sendUpdates=all" ours) acct
  checkEq "an event inviting nobody is not one this line admits"
    (send "POST" g s!"{cal}/events" (inviting [])) none
  checkEq "nothing in the account's own calendar"
    (send "POST" g "/calendar/v3/calendars/primary/events?sendUpdates=all" ours) none
  checkEq "nor in another's"
    (send "POST" g "/calendar/v3/calendars/someone@merten.dev/events?sendUpdates=all" ours) none
  checkEq "nor in one whose id only starts like the owner's"
    (send "DELETE" g "/calendar/v3/calendars/christian@merten.dev.example.org/events/e1") none
  let smartNotes := "{\"config\": {\"accessType\": \"TRUSTED\", \"entryPointAccess\": \"ALL\", " ++
    "\"artifactConfig\": {\"smartNotesConfig\": {\"autoSmartNotesGeneration\": \"ON\"}, " ++
    "\"recordingConfig\": {\"autoRecordingGeneration\": \"OFF\"}, " ++
    "\"transcriptionConfig\": {\"autoTranscriptionGeneration\": \"OFF\"}}}}"
  checkEq "creates a Meet space with Gemini's notes" (send "POST" mh "/v2/spaces" smartNotes) acct
  checkEq "creates a bare one" (send "POST" mh "/v2/spaces" "{}") acct
  checkEq "reads one" (send "GET" mh "/v2/spaces/jQCFfuBOdN5z") acct
  checkEq "turns its notes on"
    (send "PATCH" mh "/v2/spaces/jQCFfuBOdN5z?updateMask=config.artifactConfig.smartNotesConfig" smartNotes) acct
  checkEq "a space's body that is not JSON is refused, not passed unread"
    (spentOn (choose reg tok "POST" mh "/v2/spaces" "config=x" (some "text/plain"))) none
  checkEq "nor one labelled `application/json+protobuf`"
    (spentOn (choose reg tok "POST" mh "/v2/spaces" "[[1]]" (some "application/json+protobuf"))) none
  checkEq "nor JSON labelled as something else"
    (spentOn (choose reg tok "POST" mh "/v2/spaces" smartNotes (some "text/plain"))) none
  checkEq "ends no conference" (send "POST" mh "/v2/spaces/jQCFfuBOdN5z:endActiveConference" "{}") none
  checkEq "deletes no space" (send "DELETE" mh "/v2/spaces/jQCFfuBOdN5z") none
  checkEq "reads no conference records" (send "GET" mh "/v2/conferenceRecords") none
  checkEq "nor their participants" (send "GET" mh "/v2/conferenceRecords/c1/participants") none
  checkEq "nor recordings" (send "GET" mh "/v2/conferenceRecords/c1/recordings/r1") none
  checkEq "nor transcripts" (send "GET" mh "/v2/conferenceRecords/c1/transcripts/t1/entries") none
  checkEq "reads no mail" (send "GET" g "/gmail/v1/users/me/messages") none
  checkEq "and no files" (send "GET" g "/drive/v3/files") none

  group "Meet spaces are their own operations"
  let tokK ← match specToken ["calendar-keeper"] with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  checkEq "a spec writing events creates no space"
    (spentOn (choose reg tokK "POST" mh "/v2/spaces" smartNotes json)) none
  checkEq "nor configures one"
    (spentOn (choose reg tokK "PATCH" mh "/v2/spaces/s1?updateMask=config" smartNotes json)) none
  let regM ← calendarRegistry ["
spec meet-only
  max_ttl 1h
  account google-calendar/christian
    allow update_space where space is \"jQCFfuBOdN5z\"
"]
  let tokM ← match specToken ["meet-only"] with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  let sendM (m host path : String) (body : String := "") :=
    spentOn (choose regM tokM m host path body (if body.isEmpty then none else json))
  checkEq "a spec configuring one space configures it"
    (sendM "PATCH" mh "/v2/spaces/jQCFfuBOdN5z?updateMask=config" smartNotes) acct
  checkEq "and no other" (sendM "PATCH" mh "/v2/spaces/other?updateMask=config" smartNotes) none
  checkEq "creates none" (sendM "POST" mh "/v2/spaces" smartNotes) none
  checkEq "reads none" (sendM "GET" mh "/v2/spaces/jQCFfuBOdN5z") none
  checkEq "and writes no event" (sendM "POST" g s!"{cal}/events" ours) none

  group "a Google request's method override does not reach Google"
  let overriding := #[("x-http-method-override", "DELETE"), ("x-http-method", "DELETE"),
    ("x-method-override", "DELETE"), ("cookie", "SID=x"), ("x-goog-api-key", "k"),
    ("x-goog-user-project", "someone-elses-project"), ("authorization", "Bearer mine")]
  for (host, m, path, body) in [(mh, "PATCH", "/v2/spaces/jQCFfuBOdN5z?updateMask=config", smartNotes),
      (mh, "POST", "/v2/spaces", smartNotes), (g, "POST", s!"{cal}/events?sendUpdates=all", ours)] do
    match choose reg tok m host path body json [] overriding with
    | .error e => check s!"{m} {host}: decided" false e
    | .ok c => match c.outcome.authorized with
      | none => check s!"{m} {host}: authorized" false
      | some a => match Credential.bind a (Credential.Secret.ofString "access-token") with
        | .error e => check s!"{m} {host}: the credential binds" false e.toString
        | .ok out =>
          for h in ["x-http-method-override", "x-http-method", "x-method-override", "cookie",
              "x-goog-api-key", "x-goog-user-project"] do
            check s!"{m} {host}: {h} is stripped" (!Http.Headers.contains out.headers h)
          checkEq s!"{m} {host}: the account's token replaces the client's"
            (Http.Headers.findAll out.headers "authorization") #["Bearer access-token"]

def specTests : IO Unit := do
  group "the shipped extensions load and agree with their manifests"
  for (n, h) in [("github", []), ("zulip", ["z.example"]), ("caldav", ["d.example"]), ("mail", []),
                 ("taxis", ["t.example"]), ("diff-reviewer", ["r.example"]), ("google-calendar", [])] do
    let ok ← try let _ ← shipped n h; pure true catch _ => pure false
    check s!"{n}" ok

  group "a spec that does not say what it means is refused at load"
  let refused (name src : String) (needle : String) : IO Unit := do
    match ← compileErr src with
    | some e => check name ((e.splitOn needle).length > 1) e
    | none => check name false "it loaded"
  refused "no max_ttl" "spec s\n  account mail/christian\n    allow read\n" "max_ttl"
  refused "an operation the extension does not know"
    "spec s\n  max_ttl 1h\n  account mail/christian\n    allow delete_everything\n" "neither an operation"
  refused "a field the extension does not know"
    "spec s\n  max_ttl 1h\n  account mail/christian\n    allow send where colour is \"red\"\n" "not a field"
  refused "a multi-valued field without all or any"
    "spec s\n  max_ttl 1h\n  account mail/christian\n    allow send where recipient ends_with \"@x\"\n" "several values"
  refused "an `all` whose operations another line also allows"
    "spec s\n  max_ttl 1h\n  account mail/christian\n    allow send where recipient all ends_with \"@x\"\n    allow send\n" "another line"
  refused "an account of a dynamic-host service without hosts"
    "spec s\n  max_ttl 1h\n  account zulip/nohosts\n    allow read\n" "must name its `hosts`"
  refused "an account nobody installed"
    "spec s\n  max_ttl 1h\n  account mail/nobody\n    allow read\n" "no credential"
  refused "a type mismatch" "spec s\n  max_ttl 1h\n  account mail/christian\n    allow read where mailbox is 3\n" "compares with a int"

  group "the secretary"
  let reg ← registryWith [secretary]
  let tok ← match specToken ["secretary"] with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  let send (body : String) := choose reg tok "POST" "kleis-mail" "/send" body (some "application/json")
  checkEq "reads its mail, on its account"
    (spentOn (choose reg tok "GET" "kleis-mail" "/mailboxes/INBOX/messages")) (some "mail/christian")
  checkEq "flags a message"
    (spentOn (choose reg tok "POST" "kleis-mail" "/mailboxes/INBOX/messages/4/flags"
      "{\"add\": [\"\\\\Seen\"]}" (some "application/json"))) (some "mail/christian")
  checkEq "sends within merten.dev"
    (spentOn (send "{\"to\": [\"a@merten.dev\"], \"cc\": [\"b@merten.dev\"], \"subject\": \"s\", \"text\": \"t\"}"))
    (some "mail/christian")
  checkEq "does not send outside it" (spentOn (send "{\"to\": [\"a@example.org\"], \"text\": \"t\"}")) none
  checkEq "not even by bcc"
    (spentOn (send "{\"to\": [\"a@merten.dev\"], \"bcc\": [\"spy@example.org\"], \"text\": \"t\"}")) none
  checkEq "nor as a bare string" (spentOn (send "{\"to\": \"spy@example.org\", \"text\": \"t\"}")) none
  checkEq "and sends nothing with no recipient" (spentOn (send "{\"subject\": \"s\", \"text\": \"t\"}")) none
  let stage (body : String) (ctype : String := "application/octet-stream") :=
    choose reg tok "POST" "kleis-mail" "/attachments?filename=report.pdf&type=application%2Fpdf" body
      (some ctype)
  checkEq "stages a file, whose bytes nothing reads"
    (spentOn (stage "%PDF-1.4\n\x01\x02 not json {")) (some "mail/christian")
  checkEq "sends it within merten.dev"
    (spentOn (send "{\"to\": [\"a@merten.dev\"], \"text\": \"t\", \"attachments\": [\"x\"]}"))
    (some "mail/christian")
  checkEq "and not outside it, attachment or not"
    (spentOn (send "{\"to\": [\"a@example.org\"], \"text\": \"t\", \"attachments\": [\"x\"]}")) none
  checkEq "a file called JSON that is not is refused, not passed unread"
    (spentOn (stage "%PDF-1.4" "application/json")) none
  checkEq "drops a staged file"
    (spentOn (choose reg tok "DELETE" "kleis-mail" "/attachments/abc")) (some "mail/christian")
  checkEq "reads the calendar"
    (spentOn (choose reg tok "PROPFIND" "dav.example.org" "/")) (some "caldav/christian")
  checkEq "writes an event in its calendar"
    (spentOn (choose reg tok "PUT" "dav.example.org" "/calendars/christian/personal/e.ics")) (some "caldav/christian")
  checkEq "but not in another"
    (spentOn (choose reg tok "PUT" "dav.example.org" "/calendars/christian/work/e.ics")) none
  checkEq "and creates no calendars"
    (spentOn (choose reg tok "MKCALENDAR" "dav.example.org" "/calendars/christian/new/")) none
  check "a service the spec has no account for is refused, and says so"
    (match choose reg tok "GET" "zulip.home.example" "/api/v1/users/me" with
     | .error e => (e.splitOn "no account for `zulip`").length > 1
     | .ok _ => false)

  group "attaching is granted apart from sending"
  let clerkReg ← registryWith ["
spec clerk
  max_ttl 1h
  account mail/christian
    allow send
"]
  let clerk ← match specToken ["clerk"] with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  checkEq "sends"
    (spentOn (choose clerkReg clerk "POST" "kleis-mail" "/send"
      "{\"to\": [\"a@example.org\"], \"text\": \"t\"}" (some "application/json"))) (some "mail/christian")
  checkEq "but stages nothing without `attach`"
    (spentOn (choose clerkReg clerk "POST" "kleis-mail" "/attachments?filename=a.pdf" "%PDF"
      (some "application/octet-stream"))) none
  checkEq "nor drops one"
    (spentOn (choose clerkReg clerk "DELETE" "kleis-mail" "/attachments/abc")) none

  group "a compiled grant cannot be reached without its spec"
  let byName ← match specToken [] ["secretary/mail/christian"] with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  checkEq "naming it as a grant gets nothing"
    (spentOn (choose reg byName "GET" "kleis-mail" "/mailboxes")) none

  group "several accounts of one service, on several servers"
  let reg2 ← registryWith [alice]
  let tokA ← match specToken ["alice"] with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  checkEq "home server, home account"
    (spentOn (choose reg2 tokA "GET" "zulip.home.example" "/api/v1/users/me")) (some "zulip/alice-home")
  checkEq "work server, work account"
    (spentOn (choose reg2 tokA "GET" "chat.work.example" "/api/v1/users/me")) (some "zulip/alice-work")
  checkEq "sends at home"
    (spentOn (choose reg2 tokA "POST" "zulip.home.example" "/api/v1/messages"
      "type=stream&to=general&topic=t&content=hi" (some "application/x-www-form-urlencoded")))
    (some "zulip/alice-home")
  checkEq "but only reads at work"
    (spentOn (choose reg2 tokA "POST" "chat.work.example" "/api/v1/messages"
      "type=stream&to=general&topic=t&content=hi" (some "application/x-www-form-urlencoded"))) none
  checkEq "deletes nothing anywhere"
    (spentOn (choose reg2 tokA "DELETE" "zulip.home.example" "/api/v1/messages/5")) none

  group "a spec including a grant file"
  let includer := "spec worker\n  max_ttl 2h\n  grant plain-mail\n"
  let plain := "name = \"plain-mail\"\nservice = \"mail\"\ncredential = \"mail/christian\"\nmax_lifetime = \"1h\"\ndatalog = '''\ncheck if operation(\"list_mailboxes\");\nallow if grant(\"plain-mail\");\n'''\n"
  let reg3 ← registryWith [includer] [plain]
  let tokW ← match specToken ["worker"] with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  checkEq "decides as if the token named it"
    (spentOn (choose reg3 tokW "GET" "kleis-mail" "/mailboxes")) (some "mail/christian")
  checkEq "and as narrowly" (spentOn (choose reg3 tokW "GET" "kleis-mail" "/mailboxes/INBOX/messages")) none
  match reg3.spec? "worker" with
  | some s => checkEq "a token of it lives no longer than the grant allows" (reg3.specLifetime s) 3600
  | none => check "the spec loaded" false

  group "narrowing"
  let narrowed ← match Narrow.compile reg ["mail: only read"] with
    | .ok cs => pure cs
    | .error e => throw (IO.userError e)
  let tokN ← match specToken ["secretary"] [] narrowed with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  checkEq "still reads" (spentOn (choose reg tokN "GET" "kleis-mail" "/mailboxes")) (some "mail/christian")
  checkEq "no longer sends"
    (spentOn (choose reg tokN "POST" "kleis-mail" "/send" "{\"to\": [\"a@merten.dev\"], \"text\": \"t\"}"
      (some "application/json"))) none
  checkEq "leaves the calendar alone"
    (spentOn (choose reg tokN "PUT" "dav.example.org" "/calendars/christian/personal/e.ics")) (some "caldav/christian")
  check "and still holds where there is no request" (holdsWithoutRequest tokN)
  check "a narrowing naming an unknown operation is refused"
    (match Narrow.compile reg ["mail: only teleport"] with | .error _ => true | .ok _ => false)
  check "as is one for a service nobody has"
    (match Narrow.compile reg ["fax: only read"] with | .error _ => true | .ok _ => false)
  let confined ← match Narrow.compile reg ["services: mail"] with
    | .ok cs => pure cs
    | .error e => throw (IO.userError e)
  let tokS ← match specToken ["secretary"] [] confined with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  checkEq "confined to mail, it still reads mail"
    (spentOn (choose reg tokS "GET" "kleis-mail" "/mailboxes")) (some "mail/christian")
  checkEq "but no longer reaches the calendar its spec has"
    (spentOn (choose reg tokS "PROPFIND" "dav.example.org" "/")) none
  check "and still holds where there is no request" (holdsWithoutRequest tokS)
  check "confining to a service nobody has is refused"
    (match Narrow.compile reg ["services: mail, fax"] with | .error _ => true | .ok _ => false)

  group "cards"
  let card := Card.render reg tok [{ revocationIds := [], grants := [], bearer := "test"
                                     issued := 1700000000, expires := 1700003600
                                     narrowings := ["mail: only read"] }]
  for needle in ["acts as \"secretary\"", "Reads and files", "2023-11-14 23:13 UTC",
                 "send mail, only if every recipient's address ends with \"@merten.dev\"",
                 "Calendar — caldav/christian on dav.example.org",
                 "narrowed further: mail: only read"] do
    check s!"says {needle}" ((card.splitOn needle).length > 1) card

  group "setup"
  match Card.setup reg2 tokA with
  | .error e => check "setup" false e
  | .ok (_, files) =>
    let paths := files.map (·.path)
    check "a zuliprc per server" (paths.contains ".config/zulip/zulip.home.example.zuliprc"
      && paths.contains ".config/zulip/chat.work.example.zuliprc") (toString paths)
    check "and a default one" (paths.contains ".zuliprc")
    check "with placeholders, never a key"
      (files.all fun f => (f.content.splitOn "key=kleis").length > 1)
  check "a setup path may not climb out of home"
    (!Service.safeRelativePath "../.ssh/authorized_keys" && !Service.safeRelativePath "/etc/passwd"
      && !Service.safeRelativePath "a/../../b" && Service.safeRelativePath ".config/zulip/x.zuliprc")

  group "the diff-reviewer extension"
  let (_, drm) ← shipped "diff-reviewer" ["reviews.example"]
  let agent := "/api/agent/v1/repos/acme/widgets/pulls/7"
  let about := ["repository(\"acme\", \"widgets\")", "pull(7)"]
  checkEq "the job is a read of that pull request"
    (routeFacts drm "GET" "reviews.example" agent) (["operation(\"read\")"] ++ about)
  checkEq "so is its diff"
    (routeFacts drm "GET" "reviews.example" s!"{agent}/diff") (["operation(\"read\")"] ++ about)
  checkEq "a review is submit_review"
    (routeFacts drm "POST" "reviews.example" s!"{agent}/review") (["operation(\"submit_review\")"] ++ about)
  for (m, path) in [("GET", "/api/v1/jobs"), ("POST", "/api/v1/jobs/3/post"), ("POST", "/api/login"),
                    ("GET", "/"), ("GET", "/api/agent/v1/repos/acme/widgets/pulls"),
                    ("GET", "/api/agent/v1/repos/acme/widgets/pulls/seven"),
                    ("GET", s!"{agent}/review"), ("POST", agent), ("POST", s!"{agent}/diff"),
                    ("PUT", s!"{agent}/review"), ("DELETE", s!"{agent}/review"),
                    ("GET", s!"{agent}/diff/more")] do
    checkEq s!"{m} {path} is matched by nothing" (routeFacts drm m "reviews.example" path) []
  let job := "/api/agent/v1/repos/acme/widgets/proposals/0123456789abcdef"
  let repoOnly := ["repository(\"acme\", \"widgets\")"]
  checkEq "a proposal job is read_proposal of the repository, with no pull request"
    (routeFacts drm "GET" "reviews.example" job) (["operation(\"read_proposal\")"] ++ repoOnly)
  checkEq "a proposal is submit_proposal"
    (routeFacts drm "POST" "reviews.example" job) (["operation(\"submit_proposal\")"] ++ repoOnly)
  for (m, path) in [("GET", "/api/agent/v1/repos/acme/widgets/proposals"),
                    ("POST", "/api/agent/v1/repos/acme/widgets/proposals"),
                    ("GET", "/api/agent/v1/repos/acme/widgets/proposals/0123ABCD"),
                    ("GET", "/api/agent/v1/repos/acme/widgets/proposals/not-a-job"),
                    ("GET", "/api/agent/v1/repos/acme/widgets/proposals/" ++ String.ofList (List.replicate 65 'a')),
                    ("PUT", job), ("DELETE", job), ("GET", s!"{job}/accept"), ("POST", s!"{job}/accept"),
                    ("POST", "/api/v1/repos/acme/widgets/proposals"),
                    ("POST", "/api/v1/repos/acme/widgets/proposals/0123456789abcdef/accept")] do
    checkEq s!"{m} {path} is matched by nothing" (routeFacts drm m "reviews.example" path) []

  group "the reviewer"
  let rr ← reviewRegistry
  -- Read-only, and given tools anyway: none of them reaches GitHub through this spec.
  let task := ["task_fork(\"bot\", \"proj\")", "task_upstream(\"up\", \"proj\")", "task_issue(7)",
    "task_tool(\"create_pr\")", "task_tool(\"comment\")", "task_tool(\"label_issue\")",
    "task_tool(\"merge_pr\")", "task_pr_labels([\"orchestra\"])", "task_label_any(true)"]
  let rt ← match taskToken "reviewer" task with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  let dr (method path : String) (body : String := "") (t := rt) :=
    spentOn (choose rr t method "reviews.example" path body
      (if body.isEmpty then none else some "application/json"))
  let review := "{\"headSha\": \"abc\", \"prType\": null, \"review\": " ++
    "{\"decision\": \"comment\", \"body\": \"b\", \"comments\": []}}"
  let own := "/api/agent/v1/repos/up/proj/pulls/7"
  let agentToken := some "diff-reviewer/agent"
  let proposerToken := some "diff-reviewer/proposer"
  checkEq "reads its own pull request's job, on the agent token" (dr "GET" own) agentToken
  checkEq "and its diff" (dr "GET" s!"{own}/diff") agentToken
  checkEq "submits its review" (dr "POST" s!"{own}/review" review) agentToken
  checkEq "not a review nobody can read" (dr "POST" s!"{own}/review" "{\"headSha\":") none
  checkEq "not another pull request's job" (dr "GET" "/api/agent/v1/repos/up/proj/pulls/8") none
  checkEq "nor a review of it" (dr "POST" "/api/agent/v1/repos/up/proj/pulls/8/review" review) none
  checkEq "nor another repository's pull request of that number"
    (dr "GET" "/api/agent/v1/repos/other/proj/pulls/7") none
  checkEq "nor its fork's" (dr "POST" "/api/agent/v1/repos/bot/proj/pulls/7/review" review) none
  checkEq "nor another repository of its upstream's owner"
    (dr "POST" "/api/agent/v1/repos/up/other/pulls/7/review" review) none
  checkEq "a review of 200 comments is submitted"
    (dr "POST" s!"{own}/review" (agentReview 200)) agentToken
  -- 1856 facts: four scalars and three containers for the submission, nine a comment.
  check "one of 206 is too many facts, and refused as unread"
    (refusedFor (choose rr rt "POST" "reviews.example" s!"{own}/review" (agentReview 206)
      (some "application/json")) "body_truncated")
  let proposal := "{\"rubric\": \"r\", \"notes\": null}"
  checkEq "its spec names the agent account, and not the proposer's"
    ((rr.specs.find? (·.name == "reviewer")).map fun s =>
      s.accounts.map (·.account.credential) |>.filter (·.startsWith "diff-reviewer/"))
    (some ["diff-reviewer/agent"])
  checkEq "reads no proposal job, not even its own repository's"
    (dr "GET" "/api/agent/v1/repos/up/proj/proposals/0123456789abcdef") none
  checkEq "and submits no proposal"
    (dr "POST" "/api/agent/v1/repos/up/proj/proposals/0123456789abcdef" proposal) none
  checkEq "nor the scripts' API" (dr "GET" "/api/v1/jobs") none
  checkEq "nor the login" (dr "POST" "/api/login" "{\"password\": \"x\"}") none
  check "the agent token goes to no other server"
    (spentOn (choose rr rt "GET" "other.example" own)).isNone
  let factless ← match taskToken "reviewer" [] with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  checkEq "a token without the task's pull request reaches no job" (dr "GET" own (t := factless)) none
  let wrongIssuer ← match taskToken "reviewer" task (issuedBy := some "somebody") with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  let oid := String.ofList (List.replicate 40 'a')
  let gh (method host path : String) (body : String := "") (t := rt) :=
    spentOn (choose rr t method host path body (if body.isEmpty then none else some "application/json"))
  let push (repo : String) (t := rt) :=
    spentOn (choose rr t "POST" "github.com" s!"/{repo}.git/git-receive-pack"
      (Bytes.toStringLossy (pushBody [(oid, "refs/heads/x")]))
      (some "application/x-git-receive-pack-request"))
  let pat := some "github/orchestra-pat"
  checkEq "fetches the upstream on the operator's token"
    (gh "GET" "github.com" "/up/proj.git/info/refs?service=git-upload-pack") pat
  checkEq "reads its pull request through the API" (gh "GET" "api.github.com" "/repos/up/proj/pulls/7") pat
  checkEq "reads a public repository anonymously"
    (gh "GET" "api.github.com" "/repos/torvalds/linux") (some "-")
  checkEq "runs a GraphQL query"
    (gh "POST" "api.github.com" "/graphql" "{\"query\":\"query { viewer { login } }\"}")
    (some "github/orchestra-app")
  checkEq "but not under another issuer's name"
    (gh "GET" "api.github.com" "/repos/up/proj/pulls/7" (t := wrongIssuer)) none
  checkEq "pushes nowhere: not to its fork" (push "bot/proj") none
  checkEq "nor to the upstream" (push "up/proj") none
  checkEq "nor starts a push"
    (gh "GET" "github.com" "/bot/proj.git/info/refs?service=git-receive-pack") none
  let writes : List (String × String × String) := [
    ("POST", "/repos/up/proj/pulls/7/reviews", "{\"event\":\"COMMENT\",\"body\":\"x\"}"),
    ("POST", "/repos/up/proj/pulls/7/reviews", "{\"event\":\"APPROVE\"}"),
    ("POST", "/repos/up/proj/pulls/7/comments", "{\"body\":\"x\"}"),
    ("POST", "/repos/up/proj/pulls/7/comments/9/replies", "{\"body\":\"x\"}"),
    ("POST", "/repos/up/proj/issues/7/comments", "{\"body\":\"x\"}"),
    ("POST", "/repos/up/proj/issues/7/labels", "{\"labels\":[\"orchestra\"]}"),
    ("PUT", "/repos/up/proj/issues/7/labels", "{\"labels\":[\"orchestra\"]}"),
    ("DELETE", "/repos/up/proj/issues/7/labels/orchestra", ""),
    ("POST", "/repos/up/proj/labels", "{\"name\":\"orchestra\"}"),
    ("POST", "/repos/up/proj/pulls", "{\"head\":\"bot:x\",\"base\":\"main\"}"),
    ("POST", "/repos/bot/proj/pulls", "{\"head\":\"x\",\"base\":\"main\"}"),
    ("PATCH", "/repos/up/proj/pulls/7", "{\"title\":\"t\"}"),
    ("PUT", "/repos/up/proj/pulls/7/merge", "{}"),
    ("POST", "/orgs/bot/repos", "{\"name\":\"new\"}"),
    ("POST", "/graphql", "{\"query\":\"mutation { addComment(input: {}) { clientMutationId } }\"}")]
  for (m, path, body) in writes do
    checkEq s!"refuses {m} {path}" (gh m "api.github.com" path body) none
  -- A repository the App is installed on is worked on directly: fork and upstream are one.
  let direct ← match taskToken "reviewer"
      ["task_fork(\"up\", \"proj\")", "task_upstream(\"up\", \"proj\")", "task_issue(7)",
       "task_tool(\"create_pr\")", "task_tool(\"comment\")"] with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  checkEq "with its fork its upstream, it still cannot push there" (push "up/proj" (t := direct)) none
  checkEq "nor open a pull request there"
    (gh "POST" "api.github.com" "/repos/up/proj/pulls" "{\"head\":\"x\",\"base\":\"main\"}"
      (t := direct)) none
  checkEq "nor review" (gh "POST" "api.github.com" "/repos/up/proj/pulls/7/reviews"
    "{\"event\":\"COMMENT\",\"body\":\"x\"}" (t := direct)) none
  checkEq "but reads it" (gh "GET" "api.github.com" "/repos/up/proj/pulls/7" (t := direct))
    (some "github/orchestra-app")
  match Card.setup rr rt with
  | .error e => check "setup" false e
  | .ok (_, files) =>
    match files.find? (·.path == ".config/diff-reviewer/agent.json") with
    | none => check "setup writes the agent's config" false (toString (files.map (·.path)))
    | some f =>
      checkEq "setup writes the agent's config, with the placeholder token" f.content
        "{\"url\": \"https://reviews.example\", \"token\": \"kleis\"}\n"

  group "the rubric proposer"
  -- A proposal job is of a repository: an upstream, no issue, and, as for a reviewer, tools
  -- it is given anyway.
  let ptask := ["task_fork(\"bot\", \"proj\")", "task_upstream(\"up\", \"proj\")",
    "task_tool(\"create_pr\")", "task_tool(\"comment\")", "task_tool(\"label_issue\")",
    "task_tool(\"merge_pr\")", "task_pr_labels([\"orchestra\"])", "task_label_any(true)"]
  let prt ← match taskToken "rubric-proposer" ptask with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  let pr (method path : String) (body : String := "") (t := prt) :=
    spentOn (choose rr t method "reviews.example" path body
      (if body.isEmpty then none else some "application/json"))
  let ownJob := "/api/agent/v1/repos/up/proj/proposals/0123456789abcdef"
  checkEq "reads its repository's proposal job, on the proposer token" (pr "GET" ownJob) proposerToken
  checkEq "submits its proposal, on the proposer token" (pr "POST" ownJob proposal) proposerToken
  checkEq "its spec names the proposer account, and not the agent's"
    ((rr.specs.find? (·.name == "rubric-proposer")).map fun s =>
      s.accounts.map (·.account.credential) |>.filter (·.startsWith "diff-reviewer/"))
    (some ["diff-reviewer/proposer"])
  checkEq "not another repository's" (pr "GET" "/api/agent/v1/repos/other/proj/proposals/0123456789abcdef") none
  checkEq "nor its fork's" (pr "POST" "/api/agent/v1/repos/bot/proj/proposals/0123456789abcdef" proposal) none
  checkEq "nor another of its owner's" (pr "GET" "/api/agent/v1/repos/up/other/proposals/0123456789abcdef") none
  for (m, path, body) in [("GET", "/api/agent/v1/repos/up/proj/pulls/7", ""),
                          ("GET", "/api/agent/v1/repos/up/proj/pulls/7/diff", ""),
                          ("POST", "/api/agent/v1/repos/up/proj/pulls/7/review", review)] do
    checkEq s!"and no review route: {m} {path}" (pr m path body) none
  checkEq "nor the platform's own API, where a person accepts a proposal"
    (pr "POST" "/api/v1/repos/up/proj/proposals/0123456789abcdef/accept" "{}") none
  let pfactless ← match taskToken "rubric-proposer" [] with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  checkEq "a token without the task's repository reaches no proposal" (pr "GET" ownJob (t := pfactless)) none
  match Card.setup rr prt with
  | .error e => check "setup" false e
  | .ok (_, files) =>
    checkEq "setup writes the agent's config for the proposer's host, with the placeholder token"
      ((files.find? (·.path == ".config/diff-reviewer/agent.json")).map (·.content))
      (some "{\"url\": \"https://reviews.example\", \"token\": \"kleis\"}\n")
  -- The platform takes the agent token on its pull request routes only and the proposer token
  -- on its proposal routes only. Every agent route, for either token, with the task's own
  -- repository and pull request: each token spends its own account or none, never the other's.
  let routes : List (String × String × String) := [
    ("GET", own, ""), ("GET", s!"{own}/diff", ""), ("POST", s!"{own}/review", review),
    ("GET", ownJob, ""), ("POST", ownJob, proposal)]
  for (m, path, body) in routes do
    check s!"a reviewer token never spends the proposer account: {m} {path}"
      (dr m path body != proposerToken)
    check s!"a rubric-proposer token never spends the agent account: {m} {path}"
      (pr m path body != agentToken)
  -- A token naming both specs, which orchestra never derives: the route still decides the
  -- credential, the agent token on the pull request routes, the proposer token on the proposal
  -- routes.
  let bothSpecs : Except String Biscuit := do
    let facts ← task.mapM Token.factOfSource
    let (t, _) ← Token.issue (fixedKey 7)
      { grants := [], specs := ["reviewer", "rubric-proposer"], bearer := "orchestra:t-1"
        lifetime := 3600, issuedBy := some "orchestra", extraFacts := facts }
      1700000000 (fixedKey 9)
    pure t
  let both ← match bothSpecs with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  for (m, path, body, expected) in [
      ("GET", own, "", agentToken), ("GET", s!"{own}/diff", "", agentToken),
      ("POST", s!"{own}/review", review, agentToken),
      ("GET", ownJob, "", proposerToken), ("POST", ownJob, proposal, proposerToken)] do
    checkEq s!"with both specs, {m} {path} goes out on its own account" (dr m path body (t := both))
      expected
  checkEq "reads its repository on GitHub" (gh "GET" "api.github.com" "/repos/up/proj" (t := prt)) pat
  checkEq "and pushes nowhere" (push "bot/proj" (t := prt)) none
  for (m, path, body) in writes do
    checkEq s!"refuses {m} {path}" (gh m "api.github.com" path body (t := prt)) none

  group "the diff-reviewer platform, posting"
  let pt ← match taskToken "diff-reviewer-poster" [] (issuedBy := none) with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  let post (method path : String) (body : String := "") :=
    spentOn (choose rr pt method "api.github.com" path body
      (if body.isEmpty then none else some "application/json"))
  let chris := some "github/chrisflav"
  let posted := "{\"commit_id\":\"abc\",\"event\":\"COMMENT\",\"body\":\"b\",\"comments\":" ++
    "[{\"path\":\"a.lean\",\"line\":3,\"side\":\"RIGHT\",\"body\":\"c\"}]}"
  checkEq "posts a review on a listed repository, on Christian's token"
    (post "POST" "/repos/chrisflav/kleis/pulls/7/reviews" posted) chris
  checkEq "and an inline comment"
    (post "POST" "/repos/chrisflav/kleis/pulls/7/comments" "{\"body\":\"c\"}") chris
  checkEq "lists its open pull requests" (post "GET" "/repos/chrisflav/kleis/pulls?state=open") chris
  checkEq "reads one" (post "GET" "/repos/chrisflav/kleis/pulls/7") chris
  for path in ["/user", "/user/repos", "/search/issues?q=x", "/rate_limit", "/users/someone"] do
    checkEq s!"reads nothing about no repository: {path}" (post "GET" path) none
  -- Calibration's search, encoded as the platform encodes it: a space as `+`, `<=` and the
  -- offset's `+` percent-encoded.
  let q (repo : String) (rest : String := "") :=
    s!"repo:{repo}+is:pr+is:closed+reviewed-by:alice{rest}"
  let upd := "+updated:%3C%3D2026-10-01T00:00:00%2B00:00"
  let search (q : String) (params : String := "&sort=updated&order=desc&per_page=100&page=1") :=
    s!"/search/issues?q={q}{params}"
  checkEq "searches a reviewed repository's closed pull requests by reviewer"
    (post "GET" (search (q "chrisflav/kleis"))) chris
  checkEq "updated at a time or earlier" (post "GET" (search (q "chrisflav/kleis" upd))) chris
  checkEq "on a later page" (post "GET" (search (q "chrisflav/kleis" upd)
    "&sort=updated&order=desc&per_page=100&page=10")) chris
  checkEq "with q alone" (post "GET" (search (q "chrisflav/kleis") "")) chris
  checkEq "a login of 39 characters"
    (post "GET" (search s!"repo:chrisflav/kleis+is:pr+is:closed+reviewed-by:{String.ofList
      (List.replicate 39 'a')}")) chris
  checkEq "but not of 40"
    (post "GET" (search s!"repo:chrisflav/kleis+is:pr+is:closed+reviewed-by:{String.ofList
      (List.replicate 40 'a')}")) none
  for repo in ["acme/widgets", "chrisflav/kleis-fork", "chrisflav/klei", "hrisflav/kleis",
               "ChrisFlav/kleis", "chrisflav/kleis.git", "chrisflav/review-rubrics"] do
    checkEq s!"nor of {repo}" (post "GET" (search (q repo))) none
  for (what, query) in [
      ("a second repo: qualifier", q "chrisflav/kleis" "+repo:acme/widgets"),
      ("a repo: qualifier first", "repo:acme/widgets+" ++ q "chrisflav/kleis"),
      ("an org: qualifier", q "chrisflav/kleis" "+org:acme"),
      ("a user: qualifier", q "chrisflav/kleis" "+user:acme"),
      ("an OR", q "chrisflav/kleis" "+OR+repo:acme/widgets"),
      ("is:open", "repo:chrisflav/kleis+is:pr+is:open+reviewed-by:alice"),
      ("is:issue", "repo:chrisflav/kleis+is:issue+is:closed+reviewed-by:alice"),
      ("no reviewer", "repo:chrisflav/kleis+is:pr+is:closed"),
      ("an uppercase login", "repo:chrisflav/kleis+is:pr+is:closed+reviewed-by:Alice"),
      ("updated: without <=", q "chrisflav/kleis" "+updated:2026-10-01T00:00:00%2B00:00"),
      ("a time in Z", q "chrisflav/kleis" "+updated:%3C%3D2026-10-01T00:00:00Z"),
      ("a date alone", q "chrisflav/kleis" "+updated:%3C%3D2026-10-01"),
      ("a trailing space", q "chrisflav/kleis" "+"),
      ("a leading space", "+" ++ q "chrisflav/kleis"),
      ("a newline", q "chrisflav/kleis" "%0A+repo:acme/widgets")] do
    checkEq s!"nor a query with {what}" (post "GET" (search query)) none
  checkEq "nor a duplicated q, of another repository"
    (post "GET" (search (q "chrisflav/kleis") s!"&q={q "acme/widgets"}")) none
  checkEq "nor a duplicated q, of the same"
    (post "GET" (search (q "chrisflav/kleis") s!"&q={q "chrisflav/kleis"}")) none
  checkEq "nor one encoded as %71"
    (post "GET" (search (q "chrisflav/kleis") s!"&%71={q "acme/widgets"}")) none
  for (what, params) in [("sort=created", "&sort=created"), ("order=asc", "&order=asc"),
                         ("a second sort", "&sort=updated&sort=comments"),
                         ("page=0", "&page=0"), ("page=x", "&page=x"), ("per_page=", "&per_page="),
                         ("another parameter", "&sort=updated&advanced_search=true"),
                         ("a bare key", "&order=desc&x")] do
    checkEq s!"nor a search with {what}" (post "GET" (search (q "chrisflav/kleis") params)) none
  for path in ["/search/code", "/search/commits", "/search/repositories", "/search/users",
               "/search/issues/", "/search/issues/x"] do
    checkEq s!"nor another search: {path}" (post "GET" (search (q "chrisflav/kleis") |>.replace
      "/search/issues" path)) none
  checkEq "nor heads the search"
    (spentOn (choose rr pt "HEAD" "api.github.com" (search (q "chrisflav/kleis")) "")) none
  checkEq "nor sends it elsewhere"
    (spentOn (choose rr pt "GET" "github.com" (search (q "chrisflav/kleis")) "")) none
  checkEq "clones nothing, not even a listed repository"
    (spentOn (choose rr pt "GET" "github.com" "/chrisflav/kleis.git/info/refs?service=git-upload-pack")) none
  checkEq "posts a review of 200 comments"
    (post "POST" "/repos/chrisflav/kleis/pulls/7/reviews" (bigReview 200)) chris
  -- 1664 facts: three scalars and two containers for the review, eight a comment.
  check "not one of 208, which is too many facts, and refused as unread"
    (refusedFor (choose rr pt "POST" "api.github.com" "/repos/chrisflav/kleis/pulls/7/reviews"
      (bigReview 208) (some "application/json")) "body_truncated")
  checkEq "but one of 207"
    (post "POST" "/repos/chrisflav/kleis/pulls/7/reviews" (bigReview 207)) chris
  checkEq "posts no review on a repository not listed"
    (post "POST" "/repos/acme/widgets/pulls/7/reviews" posted) none
  -- Each of these is a substring of the listed name or contains it, so a list written as a
  -- string rather than a set would let some through.
  for repo in ["chrisflav/kleis-fork", "chrisflav/klei", "hrisflav/kleis", "ChrisFlav/kleis",
               "chrisflav/kleis.git", "chrisflav/kleis/x"] do
    checkEq s!"nor on {repo}" (post "POST" s!"/repos/{repo}/pulls/7/reviews" posted) none
  -- No route emits two repositories for one request, so only a world given a second one
  -- reaches the `reject`: an allowed review, with an unlisted repository beside it.
  checkEq "a request about an unlisted repository beside a listed one is refused"
    (spentOn (choose rr pt "POST" "api.github.com" "/repos/chrisflav/kleis/pulls/7/reviews" posted
      (some "application/json") [Facts.fact "repository" [.str "acme", .str "widgets"]])) none
  checkEq "nor reads one" (post "GET" "/repos/acme/widgets/pulls") none
  checkEq "comments on no issue"
    (post "POST" "/repos/chrisflav/kleis/issues/7/comments" "{\"body\":\"x\"}") none
  checkEq "merges nothing" (post "PUT" "/repos/chrisflav/kleis/pulls/7/merge" "{}") none
  checkEq "and runs no GraphQL"
    (post "POST" "/graphql" "{\"query\":\"query { viewer { login } }\"}") none

  group "the diff-reviewer platform, on its rubrics repository"
  -- Exactly the platform's routes there: its reads, by path, and a rubric proposal's tree,
  -- commit, branch under refs/heads/diff-reviewer/proposal/ and pull request from it.
  let rubrics := "/repos/chrisflav/review-rubrics"
  let sha := String.ofList (List.replicate 40 'a')
  let sha2 := String.ofList (List.replicate 40 'b')
  for path in [rubrics, s!"{rubrics}/git/ref/heads/main",
               s!"{rubrics}/git/ref/heads/diff-reviewer/proposal/acme/widgets/0123abcd",
               s!"{rubrics}/git/commits/{sha}", s!"{rubrics}/git/trees/{sha}",
               s!"{rubrics}/git/trees/{sha}?recursive=1", s!"{rubrics}/git/blobs/{sha}",
               s!"{rubrics}/compare/{sha}...{sha2}?per_page=100&page=1",
               s!"{rubrics}/commits?sha=main&path=acme/widgets&per_page=100&page=1",
               s!"{rubrics}/pulls?head=chrisflav:diff-reviewer/proposal/acme/widgets/x&state=all",
               s!"{rubrics}/pulls/3"] do
    checkEq s!"reads {path}" (post "GET" path) chris
  for path in [s!"{rubrics}/contents/acme/widgets/rubric.md", s!"{rubrics}/issues",
               s!"{rubrics}/git/trees/main", s!"{rubrics}/git/blobs/{sha}/x",
               s!"{rubrics}/pulls/3/files", s!"{rubrics}/actions/runs", s!"{rubrics}/branches",
               s!"{rubrics}/compare/main...dev"] do
    checkEq s!"reads nothing else: {path}" (post "GET" path) none
  checkEq "nor heads it" (spentOn (choose rr pt "HEAD" "api.github.com" rubrics "")) none
  checkEq "clones nothing of it"
    (spentOn (choose rr pt "GET" "github.com"
      "/chrisflav/review-rubrics.git/info/refs?service=git-upload-pack")) none
  let tree := "{\"base_tree\":\"" ++ sha ++ "\",\"tree\":[{\"path\":\"acme/widgets/rubric.md\"," ++
    "\"mode\":\"100644\",\"type\":\"blob\",\"content\":\"Check names.\\n\"}]}"
  checkEq "writes a tree" (post "POST" s!"{rubrics}/git/trees" tree) chris
  checkEq "and a commit" (post "POST" s!"{rubrics}/git/commits"
    ("{\"message\":\"m\",\"tree\":\"" ++ sha ++ "\",\"parents\":[\"" ++ sha2 ++ "\"]}")) chris
  let ref (r : String) := "{\"ref\":\"" ++ r ++ "\",\"sha\":\"" ++ sha ++ "\"}"
  checkEq "makes a proposal's branch"
    (post "POST" s!"{rubrics}/git/refs" (ref "refs/heads/diff-reviewer/proposal/acme/widgets/x"))
    chris
  for r in ["refs/heads/main", "refs/heads/diff-reviewer/other", "refs/tags/v1",
            "refs/heads/diff-reviewer/proposalx", "refs/heads/x/diff-reviewer/proposal/y"] do
    checkEq s!"and no other: {r}" (post "POST" s!"{rubrics}/git/refs" (ref r)) none
  checkEq "nor one it does not name" (post "POST" s!"{rubrics}/git/refs" "{\"sha\":\"x\"}") none
  let pull (head : String) := "{\"title\":\"t\",\"head\":\"" ++ head ++
    "\",\"base\":\"main\",\"body\":\"why\"}"
  checkEq "opens a pull request from a proposal's branch"
    (post "POST" s!"{rubrics}/pulls" (pull "diff-reviewer/proposal/acme/widgets/x")) chris
  checkEq "and from no other" (post "POST" s!"{rubrics}/pulls" (pull "main")) none
  let pullInto (base : String) := "{\"title\":\"t\",\"head\":\"diff-reviewer/proposal/acme/w/x\"," ++
    "\"base\":\"" ++ base ++ "\",\"body\":\"why\"}"
  for base in ["dev", "gh-pages", "diff-reviewer/proposal/acme/w/y", "main2"] do
    checkEq s!"nor into another branch than the rubrics': {base}"
      (post "POST" s!"{rubrics}/pulls" (pullInto base)) none
  checkEq "nor into none" (post "POST" s!"{rubrics}/pulls"
    "{\"title\":\"t\",\"head\":\"diff-reviewer/proposal/acme/w/x\",\"body\":\"why\"}") none
  let treeOf (paths : List String) := "{\"base_tree\":\"" ++ sha ++ "\",\"tree\":[" ++
    ",".intercalate (paths.map fun p => "{\"path\":\"" ++ p ++ "\",\"mode\":\"100644\"," ++
      "\"type\":\"blob\",\"content\":\"x\"}") ++ "]}"
  for paths in [[".github/workflows/x.yml"], ["acme/widgets/rubric.md", ".github/workflows/x.yml"],
                [".github"], [".github/CODEOWNERS"], ["acme/.github/x.md"],
                ["/.github/x"], ["./.github"], [".github//x"], [".GitHub/workflows/x.yml"],
                ["acme/.GITHUB/workflows/x.yml"], ["acme/widgets/.github"]] do
    checkEq s!"writes no tree with a .github segment: {paths}"
      (post "POST" s!"{rubrics}/git/trees" (treeOf paths)) none
  checkEq "but one of names that only contain it" (post "POST" s!"{rubrics}/git/trees"
    (treeOf ["acme/widgets/rubric.md", ".githubx/y", "acme/x.github/y", "acme/.github.md"]))
    chris
  -- The subtree attack: a `.github` written below the root, its subtree read, and made the root
  -- of a commit on a proposal's branch. Its first step is refused, so there is no such subtree.
  let attack := "{\"base_tree\":\"" ++ sha ++ "\",\"tree\":[{\"path\":" ++
    "\"acme/.github/workflows/x.yml\",\"mode\":\"100644\",\"type\":\"blob\"," ++
    "\"content\":\"on: push\"}]}"
  checkEq "the subtree attack: the tree with acme/.github/workflows is refused"
    (post "POST" s!"{rubrics}/git/trees" attack) none
  checkEq "while reading a subtree and committing a tree are the platform's own steps"
    (post "GET" s!"{rubrics}/git/trees/{sha}") chris
  checkEq "edits no pull request" (post "PATCH" s!"{rubrics}/pulls/3" "{\"title\":\"x\"}") none
  checkEq "merges none" (post "PUT" s!"{rubrics}/pulls/3/merge" "{}") none
  checkEq "reviews none" (post "POST" s!"{rubrics}/pulls/3/reviews" posted) none
  checkEq "comments on nothing" (post "POST" s!"{rubrics}/issues/3/comments" "{\"body\":\"x\"}")
    none
  checkEq "and pushes nothing"
    (spentOn (choose rr pt "GET" "github.com"
      "/chrisflav/review-rubrics.git/info/refs?service=git-receive-pack")) none
  -- The writes are the rubrics repository's only: not on a reviewed repository, nor another.
  for repo in ["chrisflav/kleis", "acme/widgets", "chrisflav/review-rubrics-fork"] do
    checkEq s!"writes no tree on {repo}" (post "POST" s!"/repos/{repo}/git/trees" tree) none
    checkEq s!"makes no branch on {repo}" (post "POST" s!"/repos/{repo}/git/refs"
      (ref "refs/heads/diff-reviewer/proposal/acme/widgets/x")) none
    checkEq s!"opens no pull request on {repo}" (post "POST" s!"/repos/{repo}/pulls"
      (pull "diff-reviewer/proposal/acme/widgets/x")) none
  checkEq "and reads no unlisted repository by the rubrics' routes"
    (post "GET" s!"/repos/acme/widgets/git/blobs/{sha}") none

  group "bodies built to be expensive are refused quickly"
  -- Each shape at the default prefix and at the example's 2 MiB, through the platform's review
  -- route on GitHub and a job's on the platform. `choose` decodes the whole body, as the
  -- proxy does up to its prefix.
  for bytes in [65536, 2097152] do
    for (name, body) in costlyBodies bytes do
      for (label, t, host, path) in [
          ("GitHub", pt, "api.github.com", "/repos/chrisflav/kleis/pulls/7/reviews"),
          ("diff-reviewer", rt, "reviews.example", "/api/agent/v1/repos/up/proj/pulls/7/review")] do
        checkTimed s!"{name}, {bytes} bytes, to {label}: refused in time" 2000 do
          IO.lazyPure fun _ =>
            (spentOn (choose rr t "POST" host path body (some "application/json"))).isNone
  for (label, t, host, path, limit) in [
      ("GitHub", pt, "api.github.com", "/repos/chrisflav/kleis/pulls/7/reviews", 1664),
      ("diff-reviewer", rt, "reviews.example", "/api/agent/v1/repos/up/proj/pulls/7/review", 1856)] do
    for (name, body) in costlyWithin limit do
      checkTimed s!"{name} within the limit, to {label}: read and decided in time" 2000 do
        IO.lazyPure fun _ =>
          match choose rr t "POST" host path body (some "application/json") with
          | .ok c => (c.reason.splitOn "body_truncated").length == 1
          | .error _ => false
  for (label, t, host, path, body) in [
      ("GitHub", pt, "api.github.com", "/repos/chrisflav/kleis/pulls/7/reviews", bigReview 207),
      ("diff-reviewer", rt, "reviews.example", "/api/agent/v1/repos/up/proj/pulls/7/review",
        agentReview 205)] do
    checkTimed s!"a review at the limit, to {label}: allowed in time" 2000 do
      IO.lazyPure fun _ =>
        (spentOn (choose rr t "POST" host path body (some "application/json"))).isSome

  group "every shape, read, decoded and decided in time"
  -- What a bearer can make kleis do with one body, at the default prefix and at the
  -- example's 2 MiB: read it, a few bytes at a time, decode it, and decide on it.  The
  -- bounds are generous for CI; what was measured is in the manifests' comments.
  let rep (n : Nat) (t : String) : String := String.join (List.replicate n t)
  let oid := String.ofList (List.replicate 40 'a')
  let shapes (n : Nat) : List (String × String × String × String × Option String) :=
    let api := "api.github.com"
    let keys := (List.range (n / 9)).map fun i => "\"k" ++ toString i ++ "\":0"
    let width := n / 60 / 8
    let level := ",".intercalate ((List.range width).map fun i => "\"a" ++ toString i ++ "\":1")
    [("digits", api, "/repos/up/proj/forks", "[" ++ rep (n - 2) "7" ++ "]", some "application/json"),
     ("floats", api, "/repos/up/proj/forks", "[" ++ ",".intercalate (List.replicate (n / 9) "1.5e-300") ++ "]",
       some "application/json"),
     ("\\u escapes", api, "/repos/up/proj/forks", "[\"" ++ rep ((n - 4) / 6) "\\u00e9" ++ "\"]",
       some "application/json"),
     ("surrogate pairs", api, "/repos/up/proj/forks", "[\"" ++ rep ((n - 4) / 12) "\\ud83d\\ude00" ++ "\"]",
       some "application/json"),
     ("a long string", api, "/repos/up/proj/forks", "[\"" ++ rep (n - 4) "x" ++ "\"]", some "application/json"),
     ("non-ASCII", api, "/repos/up/proj/forks", "[\"" ++ rep ((n - 4) / 4) "😀" ++ "\"]", some "application/json"),
     ("many keys", api, "/repos/up/proj/forks", "{" ++ ",".intercalate keys ++ "}", some "application/json"),
     ("one key repeated", api, "/repos/up/proj/forks", "{" ++ ",".intercalate (List.replicate (n / 6) "\"k\":0") ++ "}",
       some "application/json"),
     ("wide and 60 deep", api, "/repos/up/proj/forks", rep 60 ("{" ++ level ++ ",\"z\":") ++ "1" ++ rep 60 "}",
       some "application/json"),
     ("form, distinct names", "github.com", "/up/proj/x",
       "&".intercalate ((List.range (n / 8)).map fun i => "k" ++ toString i ++ "=v"),
       some "application/x-www-form-urlencoded"),
     ("form, one name", "github.com", "/up/proj/x", rep (n / 4) "k=v&", some "application/x-www-form-urlencoded"),
     ("form, escapes", "github.com", "/up/proj/x", "k=" ++ rep (n / 3) "%41", some "application/x-www-form-urlencoded"),
     ("multipart", "github.com", "/up/proj/x",
       "--bb\r\n" ++ rep (n / 50) "content-disposition: form-data; name=\"x\"\r\n\r\nv\r\n--bb\r\n",
       some "multipart/form-data"),
     ("multipart, long boundary", "github.com", "/up/proj/x", "--" ++ rep (n / 2) "b" ++ "\r\n" ++ rep (n / 2 - 4) "b",
       some "multipart/form-data"),
     ("GraphQL, many operations", api, "/graphql", "{\"query\":\"" ++ rep (n / 12) "query{a{b}} " ++ "\"}",
       some "application/json"),
     ("GraphQL, deep", api, "/graphql", "{\"query\":\"query" ++ rep (n / 2 - 20) "{" ++ rep (n / 2 - 20) "}" ++ "\"}",
       some "application/json"),
     ("GraphQL, strings", api, "/graphql", "{\"query\":\"query{a(x:" ++ rep (n / 4) "\\\"\\\"" ++ ")}\"}",
       some "application/json"),
     ("GraphQL, comments", api, "/graphql", "{\"query\":\"" ++ rep (n / 4) "#\\r\\n" ++ "query{a}\"}",
       some "application/json"),
     ("push, many updates", "github.com", "/up/proj.git/git-receive-pack",
       Bytes.toStringLossy (pushBody ((List.range (n / 100)).map fun i =>
         (String.ofList (List.replicate 40 '0'), "refs/heads/b" ++ toString i))),
       some "application/x-git-receive-pack-request"),
     ("push, tiny lines", "github.com", "/up/proj.git/git-receive-pack", rep (n / 5) "0005x" ++ "0000",
       some "application/x-git-receive-pack-request"),
     ("fetch, many wants", "github.com", "/up/proj.git/git-upload-pack",
       rep (n / 50) ("0032want " ++ oid ++ "\n") ++ "0000", some "application/x-git-upload-pack-request"),
     ("fetch v2, many arguments", "github.com", "/up/proj.git/git-upload-pack",
       "0014command=fetch\n" ++ rep (n / 50) ("0032want " ++ oid ++ "\n") ++ "0000",
       some "application/x-git-upload-pack-request"),
     ("the platform, a form", "reviews.example", "/api/agent/v1/repos/up/proj/pulls/7/review",
       "&".intercalate ((List.range (n / 8)).map fun i => "k" ++ toString i ++ "=v"),
       some "application/x-www-form-urlencoded")]
  for (n, bound) in [(65536, 250), (2097152, 2000)] do
    for (name, host, path, body, ct) in shapes n do
      checkTimed s!"{name}, {n} bytes: decided in time" bound do
        IO.lazyPure fun _ =>
          match choose rr rt "POST" host path body ct with
          | .ok _ => true
          | .error _ => false
  -- The form decoder itself, which github.com and the platform no longer reach by a
  -- body's label, but other services do.
  for (n, bound) in [(65536, 250), (2097152, 2000)] do
    for (name, body) in [
        ("distinct names", "&".intercalate ((List.range (n / 8)).map fun i => "k" ++ toString i ++ "=v")),
        ("one name", rep (n / 4) "k=v&"),
        ("escapes", "k=" ++ rep (n / 3) "%41")] do
      let bytes := Bytes.ofString body
      checkTimed s!"a form of {name}, {n} bytes: decoded or refused in time" bound do
        IO.lazyPure fun _ => match Wire.formDecoder.step bytes true with
          | .done _ _ => true
          | .opaque => true
          | .need _ => false
  check "a form within the pair limit is read"
    (match Wire.formDecoder.step (Bytes.ofString "a=1&b=2&a=3") true with
     | .done _ _ => true | _ => false)
  check "one past it is not"
    (match Wire.formDecoder.step (Bytes.ofString (rep (Wire.maxFormPairs + 1) "k=v&")) true with
     | .opaque => true | _ => false)
  check "a form body to github.com is read as JSON, and refused"
    (spentOn (choose rr rt "POST" "github.com" "/up/proj/x" "k=v" (some "application/x-www-form-urlencoded"))).isNone
  -- Reading: the bytes arrive a few at a time, and the decoder is asked as they do.
  let feed (data : Bytes) (piece : Nat) : IO Net.Stream := do
    let pos ← IO.mkRef 0
    pure { read := fun _ => do
             let p ← pos.get
             let e := min data.size (p + piece)
             pos.set e
             pure (data.extract p e)
           write := fun _ => pure (), close := pure (), describe := "test" }
  for (n, bound) in [(65536, 250), (2097152, 2000)] do
    let chunked := Bytes.ofString (rep (n / 6) "1\r\nx\r\n" ++ "0\r\n\r\n")
    let pkts := Bytes.ofString (rep (n / 5) "0005x")
    for (name, data, framing, decoder, piece) in [
        ("chunked JSON, 1-byte chunks, 32-byte reads", chunked, Http.Framing.chunked,
          Wire.Decoder.pure Wire.jsonDecoder, 32),
        ("chunked JSON, 1-byte chunks, 64 KiB reads", chunked, .chunked, .pure Wire.jsonDecoder, 65536),
        ("push without a flush, 16-byte reads", pkts, .length pkts.size, .pure Wire.gitReceivePackDecoder, 16),
        ("push without a flush, 512-byte reads", pkts, .length pkts.size,
          .pure Wire.gitReceivePackDecoder, 512)] do
      checkTimed s!"{name}, {n} bytes: read in time" bound do
        let stream ← feed data piece
        let _ ← Proxy.readBodyPrefix stream framing decoder ByteArray.empty n
        pure true
  -- A head, a request's or a response's, arriving 16 bytes at a time: searched once, and
  -- parsed once it has ended.
  let filler := rep 65000 "a"
  let requestHead := Bytes.ofString ("GET / HTTP/1.1\r\nhost: x\r\nx-pad: " ++ filler ++ "\r\n\r\n")
  checkTimed "a 64 KiB request head, 16 bytes at a time: read in time" 250 do
    let stream ← feed requestHead 16
    let head ← Proxy.readHead stream { maxHeadSize := 65536 } ByteArray.empty (timeoutSeconds := 0)
    pure head.isSome
  let responseHead := Bytes.ofString ("HTTP/1.1 200 OK\r\nx-pad: " ++ filler ++
    "\r\ncontent-length: 2\r\n\r\nok")
  checkTimed "a 64 KiB response head, 16 bytes at a time: read in time" 250 do
    let stream ← feed responseHead 16
    let fetched ← Net.readResponse stream "GET" 1024
    pure (fetched.status == 200 && fetched.body.size == 2)

  group "a request no route matches"
  let (_, ghm) ← shipped "github" []
  let unroutedOf (method host path : String) : List String :=
    let request : Model.Request := {
      method, scheme := "https", host, port := 443
      path := Str.pathOnly path, segments := Str.pathSegments path, query := Str.parseQuery path
      headers := #[("host", host)], bodyPrefix := ByteArray.empty, bodyComplete := true
      bodySize := some 0 }
    (ghm.contribute request none).map (Builder.Predicate.print ·.predicate)
  for (host, path) in [("github.com", "/up/proj/pull/7"),
                       ("api.github.com", "/repositories/1/pulls/2/comments")] do
    check s!"GET {host}{path} is operation(\"unrouted\")"
      ((unroutedOf "GET" host path).contains "operation(\"unrouted\")")
  check "a routed one is not" (!(unroutedOf "GET" "api.github.com" "/repos/up/proj").contains
    "operation(\"unrouted\")")
  let narrowedFetch ← match Narrow.compile rr ["github: only discover, fetch"] with
    | .ok cs => pure cs
    | .error e => throw (IO.userError e)
  let tokF ← match specToken [] [] narrowedFetch with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  let svc := Facts.fact "request_service" [.str "github"]
  check "a narrowing to fetching rejects an unrouted GitHub request"
    (!holdsWith [svc, Service.unroutedFact] tokF)
  check "and still lets a fetch through" (holdsWith [svc, Facts.fact "operation" [.str "fetch"]] tokF)
  -- A grant testing only what every request has used to allow an unrouted request; the
  -- authorizer now refuses it whatever the grant.  This is the deliberate change.
  let anyHostSrc := "name = \"any-github\"\nservice = \"github\"\ncredential = \"github/chrisflav\"\n" ++
    "max_lifetime = \"1h\"\ndatalog = '''\ncheck if request_host($h);\nallow if grant(\"any-github\");\n'''\n"
  let anyHost ← match Policy.Grant.ofToml anyHostSrc with
    | .ok g => pure g
    | .error e => throw (IO.userError e)
  let regAny : Service.Registry := { rr with grants := rr.grants.push anyHost }
  let tokAny ← match specToken [] ["any-github"] with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  checkEq "a permissive grant still allows a routed request"
    (spentOn (choose regAny tokAny "GET" "api.github.com" "/repos/up/proj")) (some "github/chrisflav")
  check "but no longer an unrouted one, and says why"
    (match choose regAny tokAny "GET" "github.com" "/up/proj/pull/7" with
     | .ok c => !c.outcome.allowed && (c.reason.splitOn "unrouted").length > 1
     | .error _ => false)
  check "and no manifest may emit operation(\"unrouted\") itself"
    (Service.Manifest.ofToml ("name = \"x\"\nhosts = [\"x.example\"]\n[credential]\nprovider = \"static\"\n" ++
      "[[route]]\nmatch = \"GET * /\"\nemit = ['operation(\"unrouted\")']\n")).toOption.isNone

  repositoryTests
  googleCalendarTests
  googleMeetTests

  group "a request's framing does not depend on how it arrives"
  let feedIn (data : Bytes) (piece : Nat) : IO Net.Stream := do
    let pos ← IO.mkRef 0
    pure { read := fun _ => do
             let p ← pos.get
             let e := min data.size (p + piece)
             pos.set e
             pure (data.extract p e)
           write := fun _ => pure (), close := pure (), describe := "test" }
  let drain (s : Net.Stream) : IO Bytes := do
    let mut acc := ByteArray.empty
    for _ in [0:100000] do
      let c ← s.read 1000000
      if c.size == 0 then break
      acc := acc ++ c
    return acc
  let second := "GET /b HTTP/1.1\r\nHost: x\r\n\r\n"
  for (name, first, expectRest) in [
      ("a head", "GET /a HTTP/1.1\r\nHost: x\r\nX-A: 1\r\n\r\n", some second),
      ("a head and an empty line", "GET /a HTTP/1.1\r\nHost: x\r\n\r\n\r\n", some ("\r\n" ++ second)),
      ("a bare-LF head", "GET /a HTTP/1.1\nHost: x\n\n", none)] do
    let data := Bytes.ofString (first ++ second)
    let mut same := true
    for piece in [1, 2, 3, 4, 5, 7, 13, 100000] do
      for pre in [0, 1, 3, 10, 17] do
        let already := data.extract 0 (min pre data.size)
        let stream ← feedIn (data.extract (min pre data.size) data.size) piece
        let got ← try
            match ← Proxy.readHead stream {} already 0 with
            | some (_, rest) => pure (some (Kleis.Bytes.toStringLossy (rest ++ (← drain stream))))
            | none => pure none
          catch _ => pure none
        if got != expectRest then same := false
    check s!"{name}, pipelined, read in pieces of every size: the same split every time" same
  -- A chunked body as kleis sends it on: its own framing, whatever the client's.
  let client := Bytes.ofString ("5;ext=1\r\n[1,2]\r\n" ++ "3\r\nabc\r\n0\r\nx-a: 1\r\n\r\nGET /next")
  for piece in [1, 4, 9, 1000] do
    let stream ← feedIn client piece
    let (head_, _) ← Proxy.readBodyPrefix stream .chunked .opaque ByteArray.empty 1000
    let sent ← IO.mkRef ByteArray.empty
    let origin : Net.Stream := { read := fun _ => pure ByteArray.empty
                                 write := fun b => sent.modify (· ++ b), close := pure (), describe := "origin" }
    let after ← Proxy.relayBody stream origin .chunked head_
    let wire := head_.raw ++ (← sent.get)
    let rest := Kleis.Bytes.toStringLossy (head_.excess ++ after ++ (← drain stream))
    check s!"pieces of {piece}: the origin gets kleis's framing, and the next request is not in it"
      (match Http.Chunked.decode wire 100 with
       | .done e n true => Kleis.Bytes.toStringLossy e == "[1,2]abc" && n == wire.size
       | _ => false)
    check s!"pieces of {piece}: no extension and no trailer reach it"
      (((Kleis.Bytes.toStringLossy wire).splitOn "ext").length == 1
        && ((Kleis.Bytes.toStringLossy wire).splitOn "x-a").length == 1)
    checkEq s!"pieces of {piece}: what followed the body is handed back" rest "GET /next"

end KleisTests
