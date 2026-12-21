import KleisTests.Specs

/-! # Decisions made on what the origin will do

A read-only group and GraphQL mutations, method overrides, Zulip's multipart bodies and `method`
field, CalDAV's `Destination`, a captured parameter given twice, a routed request with no
operation under `only`, approvals sent under another grant, and the token in `Authorization`. -/

namespace KleisTests

open Kleis LeanBiscuit
open LeanBiscuit.Token (Biscuit AuthorizerBuilder Authorizer)

/-- An extension from the repository, checked against its manifest. -/
private def shippedExt (name : String) (hosts : List String) :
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

private def recordOf (name service : String) (hosts : List String := []) : Credential.Record :=
  { name, service, provider := "static", config := .obj [], created := 0, nonce := ""
    ciphertext := "", secretFile := some "/dev/null", hosts }

private def worldCredentials : Array Credential.Record := #[
  recordOf "github/bot" "github",
  recordOf "zulip/bot" "zulip" ["z.example"],
  recordOf "caldav/c" "caldav" ["dav.example.org"]]

private def worldEnv : IO Spec.Env := do
  let exts ← [("github", []), ("zulip", ["z.example"]), ("caldav", ["dav.example.org"])].mapM
    fun (n, h) => shippedExt n h
  pure { extensions := exts, credentials := worldCredentials, grants := #[] }

/-- A registry of GitHub, Zulip and CalDAV, with these specs. -/
private def worldWith (specs : List String) : IO Service.Registry := do
  let env ← worldEnv
  let compiled ← specs.mapM fun src => match Spec.load src env with
    | .ok s => pure s
    | .error e => throw (IO.userError e)
  pure { manifests := (env.extensions.map (·.2)).toArray
         grants := (compiled.flatMap fun s => s.accounts.map (·.grant)).toArray
         extensions := (env.extensions.map (·.1)).toArray
         specs := compiled.toArray }

private def loadError (src : String) : IO (Option String) := do
  pure <| match Spec.load src (← worldEnv) with
    | .ok _ => none
    | .error e => some e

private def tokenFor (spec : String) (checks : List Builder.Check := []) : IO Biscuit :=
  match specToken [spec] [] checks with
  | .ok t => pure t
  | .error e => throw (IO.userError e)

/-- Does a token hold against these facts alone? -/
private def holdsAgainst (facts : List Builder.Fact) (token : Biscuit) : Bool :=
  let builder : AuthorizerBuilder := {
    facts := ⟨⟨"time", [.date 1700000100]⟩⟩ :: facts
    rules := [], checks := [], scopes := []
    policies := [{ queries := [{ head := ⟨"query", []⟩, body := [], expressions := [], scopes := [] }],
                   kind := .allow }]
    externs := Policy.standard, limits := {} }
  match Authorizer.build builder token with
  | .error _ => false
  | .ok a => (Authorizer.authorizeWithState a).1 |>.isOk

private def jsonString (s : String) : String := Json.render (.str s)

def decisionTests : IO Unit := do
  group "GitHub's `read` runs GraphQL queries, and no mutation"
  let reader := "spec reader\n  max_ttl 1h\n  account github/bot\n    allow read\n"
  let reg ← worldWith [reader]
  let tok ← tokenFor "reader"
  let graphql (body : String) :=
    spentOn (choose reg tok "POST" "api.github.com" "/graphql" body (some "application/json"))
  let doc (d : String) := graphql ("{\"query\":" ++ jsonString d ++ "}")
  checkEq "a query" (doc "query { viewer { login } }") (some "github/bot")
  checkEq "the shorthand query" (doc "{ viewer { login } }") (some "github/bot")
  checkEq "two queries" (doc "query A { viewer { login } } query B { rateLimit { limit } }")
    (some "github/bot")
  checkEq "not a mutation" (doc "mutation { addStar(input: {starrableId: \"x\"}) { clientMutationId } }")
    none
  checkEq "nor a mutation after a query in one document"
    (doc "query A { viewer { login } } mutation B { addStar(input: {}) { clientMutationId } }") none
  checkEq "nor a subscription" (doc "subscription { x }") none
  checkEq "nor a batch with a mutation in it"
    (graphql ("[{\"query\":\"query { viewer { login } }\"}," ++
      "{\"query\":\"mutation { addStar(input: {}) { clientMutationId } }\"}]")) none
  checkEq "nor a batch of queries" (graphql "[{\"query\":\"query { viewer { login } }\"}]") none
  checkEq "and it still reads the API" (spentOn (choose reg tok "GET" "api.github.com" "/repos/a/b"))
    (some "github/bot")
  let writer := "spec writer\n  max_ttl 1h\n  account github/bot\n    allow graphql\n"
  let regW ← worldWith [writer]
  let tokW ← tokenFor "writer"
  checkEq "a spec naming `graphql` itself runs a mutation"
    (spentOn (choose regW tokW "POST" "api.github.com" "/graphql"
      ("{\"query\":" ++ jsonString "mutation { addStar(input: {}) { clientMutationId } }" ++ "}")
      (some "application/json"))) (some "github/bot")
  let narrowedTo (lines : List String) : IO Biscuit := do
    match Narrow.compile regW lines with
    | .ok cs => tokenFor "writer" cs
    | .error e => throw (IO.userError e)
  let gqlAs (t : Biscuit) (d : String) :=
    spentOn (choose regW t "POST" "api.github.com" "/graphql" ("{\"query\":" ++ jsonString d ++ "}")
      (some "application/json"))
  let tokR ← narrowedTo ["github: only read"]
  checkEq "narrowed by `only read`, it runs a query"
    (gqlAs tokR "query { viewer { login } }") (some "github/bot")
  checkEq "and no mutation" (gqlAs tokR "mutation { addStar(input: {}) { clientMutationId } }") none
  let tokRG ← narrowedTo ["github: only read, graphql"]
  checkEq "narrowed by `only read, graphql`, it runs a mutation"
    (gqlAs tokRG "mutation { addStar(input: {}) { clientMutationId } }") (some "github/bot")
  checkEq "`only read` on another line still refuses it"
    (gqlAs (← narrowedTo ["github: only read, graphql", "github: only read"])
      "mutation { addStar(input: {}) { clientMutationId } }") none
  checkEq "two `Content-Type` fields are refused"
    (spentOn (choose regW tokW "POST" "api.github.com" "/graphql"
      ("{\"query\":" ++ jsonString "query { viewer { login } }" ++ "}") (some "application/json")
      [] #[("content-type", "application/json")])) none
  let refusedAt (name src needle : String) : IO Unit := do
    match ← loadError src with
    | some e => check name ((e.splitOn needle).length > 1) e
    | none => check name false "it loaded"
  refusedAt "`graphql` beside `read` is refused at load"
    "spec s\n  max_ttl 1h\n  account github/bot\n    allow read\n    allow graphql\n" "refuses"
  refusedAt "on the same line too"
    "spec s\n  max_ttl 1h\n  account github/bot\n    allow read, graphql\n" "refuses"
  refusedAt "and on an `approve` line beside an `allow` line naming `graphql`"
    "spec s\n  max_ttl 1h\n  account github/bot\n    allow read\n    allow graphql\n    approve graphql\n" "refuses"
  let holder := "spec holder\n  max_ttl 1h\n  account github/bot\n    allow read\n    approve graphql\n"
  let regH ← worldWith [holder]
  let tokH ← tokenFor "holder"
  let gqlH (d : String) :=
    choose regH tokH "POST" "api.github.com" "/graphql" ("{\"query\":" ++ jsonString d ++ "}")
      (some "application/json")
  let outcomeOf (c : Except String Policy.Choice) : String := match c with
    | .ok c => if c.outcome.held then "held" else if c.outcome.allowed then "allowed" else "refused"
    | .error e => e
  checkEq "`allow read` with `approve graphql` runs a query at once"
    (outcomeOf (gqlH "query { viewer { login } }")) "allowed"
  checkEq "and holds a mutation" (outcomeOf (gqlH "mutation { addStar(input: {}) { clientMutationId } }"))
    "held"
  checkEq "and still reads the API at once"
    (outcomeOf (choose regH tokH "GET" "api.github.com" "/repos/a/b")) "allowed"
  checkEq "and refuses what no line admits"
    (outcomeOf (choose regH tokH "POST" "github.com" "/a/b.git/git-receive-pack" "" none)) "refused"
  checkEq "`read` beside `push`, which shares `discover`, loads"
    (← loadError "spec s\n  max_ttl 1h\n  account github/bot\n    allow read\n    allow push\n") none
  checkEq "and so does `read` on two lines"
    (← loadError "spec s\n  max_ttl 1h\n  account github/bot\n    allow read\n    approve read\n") none

  group "a captured parameter given twice is refused"
  let discover (q : String) :=
    spentOn (choose reg tok "GET" "github.com" s!"/a/b.git/info/refs?{q}")
  checkEq "once, it is read" (discover "service=git-upload-pack") (some "github/bot")
  checkEq "twice, it is not" (discover "service=git-upload-pack&service=git-receive-pack") none
  checkEq "nor twice the same" (discover "service=git-upload-pack&service=git-upload-pack") none
  checkEq "a parameter no route captures may repeat"
    (spentOn (choose reg tok "GET" "api.github.com" "/repos/a/b/issues?labels=x&labels=y"))
    (some "github/bot")

  group "a method override does not reach any origin"
  let wire : Http.Request := {
    method := "POST", target := "/api/v1/messages", version := "HTTP/1.1"
    headers := #[("host", "z.example"), ("x-http-method-override", "DELETE"),
      ("x-http-method", "DELETE"), ("x-method-override", "DELETE"), ("x-other", "kept")]
    framing := .empty }
  match Model.Request.ofWire wire "https" none ByteArray.empty true with
  | .error e => check "the request is read" false e
  | .ok r =>
    for h in Model.methodOverrideHeaders do
      check s!"{h} is removed" (!Http.Headers.contains r.headers h)
    check "and another field is kept" (Http.Headers.contains r.headers "x-other")

  group "Zulip bodies are read as forms, and only as forms"
  let zspec := "spec z\n  max_ttl 1h\n  account zulip/bot\n    allow read, write\n"
  let regZ ← worldWith [zspec]
  let tokZ ← tokenFor "z"
  let send (body : String) (ctype : String) :=
    spentOn (choose regZ tokZ "POST" "z.example" "/api/v1/messages" body (some ctype))
  let form := "type=stream&to=general&topic=t&content=hi"
  checkEq "a form is read" (send form "application/x-www-form-urlencoded") (some "zulip/bot")
  checkEq "a multipart body is not"
    (send ("--x\r\nContent-Disposition: form-data; name=\"type\"\r\n\r\nstream\r\n--x--\r\n")
      "multipart/form-data; boundary=x") none
  checkEq "whatever its subtype or case" (send form "Multipart/Mixed; boundary=x") none
  checkEq "nor a form with a second `Content-Type`"
    (spentOn (choose regZ tokZ "POST" "z.example" "/api/v1/messages" form
      (some "application/x-www-form-urlencoded") [] #[("content-type", "multipart/form-data; boundary=x")]))
    none
  checkEq "a form with a `method` field is not" (send (form ++ "&method=DELETE")
    "application/x-www-form-urlencoded") none
  checkEq "nor with one under another label" (send ("method=DELETE&" ++ form) "text/plain") none
  checkEq "an upload is still multipart"
    (spentOn (choose regZ tokZ "POST" "z.example" "/api/v1/user_uploads"
      "--x\r\nContent-Disposition: form-data; name=\"f\"; filename=\"a.txt\"\r\n\r\nhi\r\n--x--\r\n"
      (some "multipart/form-data; boundary=x"))) (some "zulip/bot")

  group "a CalDAV copy or move is bounded by its destination"
  let bounded := "spec moves\n  max_ttl 1h\n  account caldav/c\n    allow read\n" ++
    "    allow write, delete where path starts_with \"cal/a/\"\n" ++
    "    allow manage where path starts_with \"cal/a/\" and destination starts_with \"cal/a/\"\n"
  let pathOnly := "spec pathonly\n  max_ttl 1h\n  account caldav/c\n" ++
    "    allow manage where path starts_with \"cal/a/\"\n"
  let regC ← worldWith [bounded, pathOnly]
  let tokB ← tokenFor "moves"
  let tokP ← tokenFor "pathonly"
  let dav (t : Biscuit) (m path : String) (headers : Http.Headers := #[]) :=
    spentOn (choose regC t m "dav.example.org" path "" none [] headers)
  let dest (d : String) : Http.Headers := #[("destination", d)]
  checkEq "a move within the bound"
    (dav tokB "MOVE" "/cal/a/x.ics" (dest "https://dav.example.org/cal/a/y.ics")) (some "caldav/c")
  checkEq "named by its path alone" (dav tokB "COPY" "/cal/a/x.ics" (dest "/cal/a/y.ics"))
    (some "caldav/c")
  checkEq "not out of it" (dav tokB "MOVE" "/cal/a/x.ics" (dest "https://dav.example.org/cal/b/x.ics"))
    none
  checkEq "nor out of it by a dot segment"
    (dav tokB "MOVE" "/cal/a/x.ics" (dest "https://dav.example.org/cal/a/../b/x.ics")) none
  checkEq "nor by an encoded one"
    (dav tokB "MOVE" "/cal/a/x.ics" (dest "https://dav.example.org/cal/a/%2e%2e/b/x.ics")) none
  checkEq "nor by an encoded separator"
    (dav tokB "MOVE" "/cal/a/x.ics" (dest "https://dav.example.org/cal/a/..%2Fb/x.ics")) none
  checkEq "nor with a query" (dav tokB "MOVE" "/cal/a/x.ics" (dest "/cal/a/y.ics?x=1")) none
  checkEq "nor with an empty segment" (dav tokB "MOVE" "/cal/a/x.ics" (dest "/cal/a//y.ics")) none
  checkEq "nor as a network-path reference"
    (dav tokB "MOVE" "/cal/a/x.ics" (dest "//other.example/cal/a/y.ics")) none
  checkEq "whose host would be `cal`" (dav tokB "MOVE" "/cal/a/x.ics" (dest "//cal/a/y.ics")) none
  checkEq "a collection's trailing `/` is read"
    (dav tokB "MOVE" "/cal/a/x/" (dest "https://dav.example.org/cal/a/y/")) (some "caldav/c")
  checkEq "nor to another host" (dav tokB "MOVE" "/cal/a/x.ics" (dest "https://other.example/cal/a/y.ics"))
    none
  checkEq "nor with two destinations"
    (dav tokB "MOVE" "/cal/a/x.ics" #[("destination", "/cal/a/y.ics"), ("destination", "/cal/b/y.ics")])
    none
  checkEq "a line bounding the destination admits nothing without one"
    (dav tokB "MKCALENDAR" "/cal/a/new/") none
  checkEq "a line bounding only the path admits no move"
    (dav tokP "MOVE" "/cal/a/x.ics" (dest "https://dav.example.org/cal/b/x.ics")) none
  checkEq "not even within it" (dav tokP "COPY" "/cal/a/x.ics" (dest "/cal/a/y.ics")) none
  checkEq "nor one without a destination, which the server would refuse"
    (dav tokP "MOVE" "/cal/a/x.ics") (some "caldav/c")
  checkEq "and what has no destination, as before" (dav tokP "MKCALENDAR" "/cal/a/new/")
    (some "caldav/c")
  checkEq "writes are bounded as before" (dav tokB "PUT" "/cal/a/e.ics") (some "caldav/c")
  checkEq "and refused outside" (dav tokB "PUT" "/cal/b/e.ics") none

  group "`only` refuses a routed request that names no operation"
  let only ← match Narrow.compile regZ ["zulip: only read"] with
    | .ok cs => pure cs
    | .error e => throw (IO.userError e)
  let tokO ← tokenFor "z" only
  let svc := Facts.fact "request_service" [.str "zulip"]
  check "an operation it names" (holdsAgainst [svc, Facts.fact "operation" [.str "read"]] tokO)
  check "not one it does not" (!holdsAgainst [svc, Facts.fact "operation" [.str "send_message"]] tokO)
  check "nor none" (!holdsAgainst [svc, Facts.fact "request_lacks" [.str "operation"]] tokO)
  check "another service's request is left alone"
    (holdsAgainst [Facts.fact "request_service" [.str "caldav"],
      Facts.fact "request_lacks" [.str "operation"]] tokO)
  let (_, zm) ← shippedExt "zulip" ["z.example"]
  checkEq "kleis says when a request names no operation"
    ((zm.lacking [Facts.fact "endpoint" [.str "x"]]).map (Builder.Predicate.print ·.predicate))
    ["request_lacks(\"repository\")", "request_lacks(\"operation\")"]
  checkEq "and not when it names one"
    ((zm.lacking [Facts.fact "operation" [.str "read"]]).map (Builder.Predicate.print ·.predicate))
    ["request_lacks(\"repository\")"]

  group "the token is not sent on in `Authorization`"
  let basic (s : String) := "Basic " ++ Kleis.Base64.encode s.toUTF8
  let stripped (hs : Http.Headers) := !Http.Headers.contains (Proxy.withoutTokenField hs) "authorization"
  check "a bearer token there is removed" (stripped #[("authorization", "Bearer tok")])
  check "so is one in basic authentication" (stripped #[("authorization", basic "x:tok")])
  check "the client's own is kept beside Proxy-Authorization"
    (!stripped #[("proxy-authorization", "Bearer tok"), ("authorization", "Bearer theirs")])
  check "and beside X-Kleis-Token" (!stripped #[("x-kleis-token", "tok"), ("authorization", basic "u:p")])
  check "but not when it carries the token too"
    (stripped #[("proxy-authorization", "Bearer tok"), ("authorization", "Bearer tok")])
  check "in basic authentication" (stripped #[("x-kleis-token", "tok"), ("authorization", basic "tok:")])
  check "or under another scheme" (stripped #[("proxy-authorization", basic "x:tok"), ("authorization", "token tok")])
  check "every such field is removed, and the client's own kept"
    (Proxy.withoutTokenField #[("proxy-authorization", "Bearer tok"), ("authorization", "Bearer tok"),
      ("authorization", "Bearer theirs")] == #[("proxy-authorization", "Bearer tok"),
      ("authorization", "Bearer theirs")])

end KleisTests
