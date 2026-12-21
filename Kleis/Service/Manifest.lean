import Kleis.Facts.Route
import Kleis.Util.Toml
import Kleis.Wire.Registry

/-!
# Service manifests

One file describes one upstream service: which hosts it owns, how its
credential is attached, what its requests *mean*, and which decoder reads its
bodies.  Nothing else in the system knows that GitHub exists.

## Manifests cannot escalate

A manifest contributes facts and rules and nothing else.  A `check` or a
`policy` in a manifest is a load error, not a warning — this is the property
that makes it safe to install a manifest you did not write, and enforcing it at
load time rather than at decision time means a bad manifest cannot be sitting
in a directory waiting for the right request.

Only a grant, which the owner of a credential writes, may `allow`.
-/

namespace Kleis
namespace Service

open LeanBiscuit

/-- Where a credential goes in the outgoing request. -/
inductive InjectKind where
  /-- A header field, whose value is the rendered template. -/
  | header
  /-- A query parameter. -/
  | query
  /-- HTTP basic authentication, the template giving `user:password`. -/
  | basic
  deriving Repr, DecidableEq, Inhabited

/-- One place a credential is written into a request.

A service can need more than one, and can need *different* ones per host: a
GitHub token is `Authorization: Bearer` to the REST API and HTTP basic
authentication to the git endpoints, which is the sort of thing only the real
service tells you.  `hosts` is empty for an injection that applies everywhere. -/
structure Injection where
  /-- Which kind of injection. -/
  kind : InjectKind
  /-- The header field or query parameter name. -/
  name : String
  /-- The value, with `{{secret}}` where the secret goes. -/
  template : String
  /-- The hosts this applies to; empty means all of the credential's. -/
  hosts : List String := []
  deriving Repr, Inhabited

/-- Does this injection apply to a request for this host? -/
def Injection.appliesTo (i : Injection) (host : String) : Bool :=
  i.hosts.isEmpty || i.hosts.any fun h => Facts.hostMatches h host

/-- How this service's credential is obtained and attached. -/
structure CredentialSpec where
  /-- The provider name: `static`, `oauth2`, `github-app`, `exec`. -/
  provider : String
  /-- The only hosts the credential may ever be sent to. -/
  hosts : List String
  /-- Where it goes. -/
  inject : List Injection
  /-- Header fields removed from the client's request before forwarding. -/
  strip : List String
  /-- Provider-specific settings, passed through untouched. -/
  config : Json
  /-- Whether the credential may go over plain HTTP.  No by default: a credential
  sent in the clear to `http://api.github.com` is a credential anyone on the path
  can read, and the request that asked for that is the bearer's to make, not the
  credential owner's.  For a local test origin, and little else. -/
  allowPlaintext : Bool := false
  deriving Inhabited

/-- A media type bound to a decoder, optionally only for the requests one
pattern matches.

The pattern is what lets a service whose API is mostly one format carve out an
endpoint that is another wearing the same media type: GitHub's GraphQL endpoint
takes `application/json` like the rest of its API, and only there is the
`query` field a document worth reading.  The first binding that applies wins,
so a narrow one is written above a broad one.

`media = ["*"]` binds a decoder whatever the client says the body is.  That is
what a route the policy reads the body of needs: a decoder chosen by media type
is chosen by the client, and a client that labels a JSON body `text/plain` would
otherwise send it past every check written over the decoded body — when the
origin parses it as JSON regardless.

`decoder = "refuse"` is the other side of that: below a binding of the media type
a manifest means to read, `media = ["*"]` bound to it refuses every body labelled
otherwise, for an origin that reads another label differently.  A media type may be written
`type/*`, which covers every subtype of `type`: `multipart/*`.

`refuse_keys` names top-level keys a body read by the binding may not have: a body that has one
is undecodable, and refused.  For a key an origin gives a meaning beyond its parameters, such as
a form field `method` that it runs the request as. -/
structure DecoderBinding where
  /-- The media types this covers. -/
  media : List String
  /-- The decoder's registry name, or `exec:<command>`. -/
  decoder : String
  /-- The requests it is limited to, if it is. -/
  when : Option Facts.Pattern := none
  /-- Top-level keys that make a decoded body undecodable. -/
  refuseKeys : List String := []
  deriving Repr, Inhabited

/-- A service. -/
structure Manifest where
  /-- The service's name, which is how a grant refers to it. -/
  name : String
  /-- Every host this manifest claims. -/
  hosts : List String
  /-- The interception modes it supports: `rewrite`, `connect`, `transparent`. -/
  modes : List String
  /-- The credential. -/
  credential : CredentialSpec
  /-- Routes, in order; every one that matches contributes its facts. -/
  routes : List Facts.Route
  /-- Facts the manifest asserts unconditionally. -/
  facts : List Builder.Fact
  /-- Rules deriving semantic facts from primitive ones. -/
  rules : List Builder.Rule
  /-- Media types bound to decoders. -/
  decoders : List DecoderBinding
  /-- The decoder for a body whose media type matched nothing. -/
  defaultDecoder : Option String
  /-- The largest number of body facts to emit. -/
  maxBodyFacts : Nat
  /-- The largest body prefix a decoder may be given. -/
  maxDecodePrefix : Nat
  /-- The predicates that say what resource a request is about, in order of
  preference: `repository` for `repository(owner, repo)`, read as `owner/repo`.
  A grant routes credentials by these (`Policy.Grant.routes`). -/
  resourceNames : List String := ["repository"]
  /-- Further predicates whose absence kleis asserts, as `request_lacks(name)` (`lacking`): a
  fact only some requests carry, such as WebDAV's `destination`, which a spec's condition on
  another field must not let pass unbounded (`Service.Field.paired`). -/
  lacks : List String := []
  /-- The SHA-256 of the source, hex, recorded in the audit log so a decision
  can be replayed against the manifest that made it. -/
  version : String
  deriving Inhabited

/-- Read the string elements of an array field. -/
private def strings (j : Json) (k : String) : List String :=
  (j.arr? k).filterMap Json.asString?

/-- Read an injection from a table. -/
private def injectionOf (j : Json) : Except String Injection := do
  let kind ← match j.str? "kind" with
    | some "header" => pure InjectKind.header
    | some "query" => pure InjectKind.query
    | some "basic" => pure InjectKind.basic
    | some k => throw s!"unknown injection kind `{k}`"
    | none => throw "an injection needs a `kind`"
  let name ← match j.str? "name" with
    | some n => pure n
    | none => if kind == .basic then pure "authorization" else throw "an injection needs a `name`"
  let template ← match j.str? "template" with
    | some t => pure t
    | none => throw "an injection needs a `template`"
  pure { kind, name := Str.toLowerAscii name, template
         hosts := (strings j "hosts").map Str.toLowerAscii }

/-- Read a route from a table. -/
private def routeOf (j : Json) : Except String Facts.Route := do
  let matchLine ← match j.str? "match" with
    | some m => pure m
    | none => throw "a route needs a `match`"
  let pattern ← Facts.Pattern.parse matchLine
  let captures ← match (j.field? "capture").getD (.obj []) with
    | .obj fields => fields.mapM fun (name, v) => do
      match v.asString? with
      | some s => pure (name, ← Facts.Source.parse s)
      | none => throw s!"the capture `{name}` must be a string"
    | _ => throw "`capture` must be a table"
  -- Every emitted fact is parsed here, once, so that a captured value is
  -- substituted as a term and can never be read as syntax.
  --
  -- The template is parsed inside a `check`, not as a fact: a fact has to be
  -- ground and a template is exactly a fact that is not yet, so the parser
  -- would reject `repository($owner, $repo)` on its own.  A check's query body
  -- is a list of predicates, variables and all, which is what a template is.
  let template (src : String) : Except String Builder.Fact :=
    let src := Str.stripSuffix (Str.trim src) ";"
    match Parser.parseAuthorizer s!"check if {src};" with
    | .error e => throw s!"in `{src}`: {e}"
    | .ok r =>
      match r.checks with
      | [c] =>
        match c.queries with
        | [q] =>
          if !q.expressions.isEmpty then
            throw s!"a route emits a fact, not an expression: `{src}`"
          else match q.body with
            | [pred] => .ok (Builder.Fact.mk pred)
            | [] => throw s!"`{src}` emits nothing"
            | _ => throw s!"`{src}` emits more than one fact; use separate entries"
        | _ => throw s!"`{src}` is not a single fact"
      | _ => throw s!"`{src}` is not a single fact"
  let emit ← (strings j "emit").mapM template
  let onSuccess ← (strings j "on_success").mapM template
  pure { pattern, captures, emit, onSuccess,
         responseGated := (j.bool? "response_gated").getD false }

/-- Read a decoder binding. -/
private def decoderOf (j : Json) : Except String DecoderBinding := do
  let decoder ← match j.str? "decoder" with
    | some d => pure d
    | none => throw "a decoder binding needs a `decoder`"
  let when ← match j.str? "match" with
    | some m => some <$> Facts.Pattern.parse m
    | none => pure none
  pure { media := (strings j "media").map (fun m => Str.toLowerAscii (Str.trim m)), decoder, when
         refuseKeys := strings j "refuse_keys" }

/-- Read the manifest's datalog: facts and rules only. -/
private def datalogOf (source : String) : Except String (List Builder.Fact × List Builder.Rule) :=
  match Parser.parseAuthorizer source with
  | .error e => throw s!"in the manifest's datalog: {e}"
  | .ok r =>
    if !r.checks.isEmpty then
      throw "a manifest may not contain a check; only a grant decides authority"
    else if !r.policies.isEmpty then
      throw "a manifest may not contain a policy; only a grant may allow"
    -- Which credential a request is spent on is the grant's to say; a manifest
    -- deriving it would be a manifest choosing whose token goes out.
    else if r.rules.any (·.head.name == "use_credential")
         || r.facts.any (·.predicate.name == "use_credential") then
      throw "a manifest may not derive `use_credential`; only a grant chooses a credential"
    else .ok (r.facts, r.rules)

/-- The operation of a request to a service that no route of its manifest matches.  No
manifest may emit it, so it means exactly that, and the authorizer refuses it. -/
def unroutedOperation : String := "unrouted"

/-- `operation("unrouted")`. -/
def unroutedFact : Builder.Fact := ⟨⟨"operation", [.str unroutedOperation]⟩⟩

/-- Read a manifest from TOML source. -/
def Manifest.ofToml (source : String) (dynamicHosts : Option (List String) := none) :
    Except String Manifest := do
  let j ← Toml.parse source
  let name ← match j.str? "name" with
    | some n => pure n
    | none => throw "a manifest needs a `name`"
  -- An extension whose servers vary from account to account (Zulip, CalDAV) has no hosts
  -- of its own: it claims whichever its accounts are bound to, which may be none yet.
  let hosts ← match dynamicHosts with
    | some hs =>
      if !(strings j "hosts").isEmpty then
        throw "a manifest whose hosts come from its accounts may not list `hosts` itself"
      pure (hs.map Str.toLowerAscii)
    | none =>
      let hs := (strings j "hosts").map Str.toLowerAscii
      if hs.isEmpty then throw "a manifest needs at least one host"
      pure hs
  let credJson := (j.field? "credential").getD (.obj [])
  let credential : CredentialSpec := {
    provider := (credJson.str? "provider").getD "static"
    hosts := match strings credJson "hosts" with
      | [] => hosts
      | hs => hs.map Str.toLowerAscii
    inject := ← ((credJson.arr? "inject").mapM injectionOf)
    strip := (strings credJson "strip").map Str.toLowerAscii
    config := credJson
    allowPlaintext := (credJson.bool? "allow_plaintext").getD false
  }
  for h in credential.hosts do
    if !hosts.contains h then
      throw s!"the credential is bound to `{h}`, which the manifest does not claim"
  let routes ← (j.arr? "route").mapM routeOf
  for rt in routes do
    for f in rt.emit do
      let reserved := match f.predicate.terms with
        | [.str o] => o == unroutedOperation
        | _ => false
      if f.predicate.name == "operation" && reserved then
        throw s!"`operation(\"{unroutedOperation}\")` is reserved for a request no route matches"
  let (facts, rules) ← datalogOf ((j.str? "datalog").getD "")
  let decoders ← (j.arr? "decoder").mapM decoderOf
  pure {
    name, hosts
    modes := match strings j "modes" with
      | [] => ["rewrite", "connect", "transparent"]
      | ms => ms
    credential, routes, facts, rules, decoders
    defaultDecoder := j.str? "default_decoder"
    maxBodyFacts := ((j.int? "max_body_facts").getD 256).toNat
    maxDecodePrefix := ((j.int? "max_decode_prefix").getD 65536).toNat
    resourceNames := match (j.arr? "resources").filterMap Json.asString? with
      | [] => ["repository"]
      | ns => ns
    lacks := strings j "lacks"
    version := Bytes.toHex (Sha256.hash (Bytes.ofString source))
  }

/-- Does this manifest claim the host? -/
def Manifest.claims (m : Manifest) (host : String) : Bool :=
  m.hosts.any fun h => Facts.hostMatches h host

/-- May the credential be sent to this host?

The check every redirect goes back through.  A host the manifest claims but the
credential is not bound to is proxied without the credential, not refused: the
request is still the client's to make, it just does not get to spend anything. -/
def Manifest.mayCredentialReach (m : Manifest) (host : String) : Bool :=
  m.credential.hosts.any fun h => Facts.hostMatches h host

/-- The decoder to use for a body, from its media type. -/
def Manifest.decoderFor (m : Manifest) (contentType : Option String)
    (request : Option Model.Request := none) : Wire.Decoder :=
  let bare := (contentType.getD "").splitOn ";" |>.headD "" |> Str.trim |> Str.toLowerAscii
  -- A binding limited to some requests applies only when the request is known
  -- and matches; without the request, only the unconditional ones are candidates.
  let covers (media : String) : Bool :=
    media == bare || media == "*"
      || (media.endsWith "/*" && bare.startsWith (Str.stripSuffix media "*"))
  let applies (b : DecoderBinding) : Bool :=
    b.media.any covers && match b.when, request with
      | none, _ => true
      | some p, some r => (p.match? r).isSome
      | some _, none => false
  let binding := m.decoders.find? applies
  let name := (binding.map (·.decoder)).orElse fun _ =>
    (Wire.byMedia? bare).map (·.name) |>.orElse fun _ => m.defaultDecoder
  let refuseKeys := (binding.map (·.refuseKeys)).getD []
  match name with
  | none => .opaque
  | some n =>
    if n.startsWith "exec:" then
      match ((Str.stripPrefix n "exec:").splitOn " ").filter (!·.isEmpty) with
      | [] => .opaque
      | cmd :: args => .exec cmd args
    else match Wire.byName? n with
      | some d => .pure (if refuseKeys.isEmpty then d else d.refusingKeys refuseKeys)
      | none => .opaque

/-- The decoder for a request's body, from its `Content-Type` fields. A request with more than
one, where any of them would be read by a configured decoder, gets `refuseDecoder`: its body is
undecodable and refused, rather than read as the first while the origin may read another. -/
def Manifest.decoderOfHeaders (m : Manifest) (headers : Http.Headers)
    (request : Option Model.Request := none) : Wire.Decoder :=
  match (Http.Headers.findAll headers "content-type").toList with
  | [] => m.decoderFor none request
  | [c] => m.decoderFor (some c) request
  | cs =>
    if cs.any (fun c => (m.decoderFor (some c) request).configured) then .pure Wire.refuseDecoder
    else .opaque

/-- The facts and rules a manifest contributes to an authorizer, given a
request and its decoded body. -/
def Manifest.contribute (m : Manifest) (r : Model.Request) (body : Option LeanBiscuit.Datalog.Value) :
    List Builder.Fact :=
  let routed := m.routes.filterMap fun rt => rt.apply r body
  -- A capture a matching route cannot read unambiguously — a query parameter given twice — is
  -- said, and refused by the authorizer's guard rather than decided on one reading of it.
  let unreadable := (m.routes.filterMap (·.unreadable? r)).eraseDups.map fun src =>
    (⟨⟨"request_unreadable", [.str src]⟩⟩ : Builder.Fact)
  -- A request no route matches is still about this service, and says so: without an
  -- `operation` fact a narrowing over operations (`reject if …, operation($op), …`)
  -- would have nothing to reject, and the request would pass it.
  m.facts ++ unreadable ++ (if routed.isEmpty then [unroutedFact] else routed.flatten)

/-- The resources a set of facts says a request is about: each fact under one of
the manifest's `resources` predicates, its string terms joined with `/`, in the
order the predicates are listed. -/
def Manifest.resourcesOf (m : Manifest) (facts : List Builder.Fact) : List String :=
  m.resourceNames.flatMap fun n => facts.filterMap fun f =>
    if f.predicate.name != n then none
    else
      let parts := f.predicate.terms.filterMap fun t => match t with
        | .str s => some s
        | _ => none
      if parts.isEmpty then none else some ("/".intercalate parts)

/-- `request_lacks(name)` for each of the manifest's `resources` predicates that no fact
here is under: what the request is *not* about, said as a fact.

Datalog cannot ask whether a fact is absent, so a narrowing to some repositories could
reject a request about another repository but not one about none at all — `GET /user`,
a search, a GraphQL query. kleis computes the absence instead, and asserts it; a
`reject if request_lacks("repository")` then fires on exactly those requests. A fact
anyone else adds cannot take it away, and `request_` is reserved to the proxy.

The same is asserted for `operation`, so that a narrowing to some operations refuses a request
a route matched without saying what operation it is, and for the manifest's `lacks`. -/
def Manifest.lacking (m : Manifest) (facts : List Builder.Fact) : List Builder.Fact :=
  (m.resourceNames ++ ["operation"] ++ m.lacks).eraseDups.filterMap fun n =>
    if facts.any (·.predicate.name == n) then none
    else some ⟨⟨"request_lacks", [.str n]⟩⟩

/-- The owner of what a request is about: the first string term of the first fact
under one of the manifest's `resources` predicates — `repository(owner, repo)`,
`new_repository(org, name)`, `organization(org)` — taken as the term itself rather
than split back out of `resourcesOf`, whose `/` a percent-decoded segment may
contain.  What a provider minting per owner mints for, so a manifest whose
resources are about more than one owner should list the one to mint for first. -/
def Manifest.ownerOf (m : Manifest) (facts : List Builder.Fact) : Option String :=
  (m.resourceNames.flatMap fun n => facts.filterMap fun f =>
    if f.predicate.name != n then none
    else f.predicate.terms.findSome? fun t => match t with
      | .str s => some s
      | _ => none).head?

/-- The facts every route matching this request asks to be remembered if it
succeeds. -/
def Manifest.remember (m : Manifest) (r : Model.Request)
    (body : Option LeanBiscuit.Datalog.Value) : List Builder.Fact :=
  m.routes.flatMap (·.remember r body)

/-- Every predicate name this manifest gives meaning to: what its routes emit or
remember, and what its datalog asserts or derives.  No issuer may state these. -/
def Manifest.vocabulary (m : Manifest) : List String :=
  (m.routes.flatMap fun rt => (rt.emit ++ rt.onSuccess).map (·.predicate.name))
    ++ m.facts.map (·.predicate.name) ++ m.rules.map (·.head.name)

/-- Does any route matching this request want the response checked? -/
def Manifest.gatesResponse (m : Manifest) (r : Model.Request)
    (body : Option LeanBiscuit.Datalog.Value) : Bool :=
  m.routes.any fun rt => rt.responseGated && (rt.apply r body).isSome

end Service
end Kleis
