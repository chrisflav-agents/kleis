import Kleis.Util.Toml
import Kleis.Service.Manifest

/-!
# Grants

A grant is what the owner of a credential writes: the conditions under which
that credential may be spent, in datalog, and the ceiling on how long a token
naming it may live.

The grant is the only contributor that may `allow`.  A manifest describes what
a request *is*; a token says which grant it is claiming and narrows it further;
the grant decides.  Keeping the decision in one file, written by one party,
means "who can authorise this" has a one-word answer.
-/

namespace Kleis
namespace Policy

open LeanBiscuit

/-- Parse a duration: a number followed by `s`, `m`, `h` or `d`. -/
def parseDuration? (s : String) : Option Nat := do
  let s := Str.trim s
  if s.isEmpty then none else
    let unit := (s.takeEnd 1).toString
    let (numText, mult) :=
      match unit with
      | "s" => ((s.dropEnd 1).toString, 1)
      | "m" => ((s.dropEnd 1).toString, 60)
      | "h" => ((s.dropEnd 1).toString, 3600)
      | "d" => ((s.dropEnd 1).toString, 86400)
      | _ => (s, 1)
    let n ← numText.toNat?
    some (n * mult)

/-- A credential to spend on the resources some patterns match. -/
structure CredentialRoute where
  /-- `owner/repo`, `owner/*` or `*`. -/
  resources : List String
  /-- The credential, or `none` to forward these without one. -/
  credential : Option String
  deriving Repr, Inhabited

/-- How specifically a pattern matches a resource: `none` if it does not, and
higher for a more specific match. -/
def resourceMatch (pattern resource : String) : Option Nat :=
  if pattern == "*" then some 1
  else if pattern.endsWith "/*" then
    let owner := (pattern.dropEnd 2).toString
    if resource == owner || resource.startsWith (owner ++ "/") then some 2 else none
  else if pattern == resource then some 3
  else none

/-- What `rewriteApprovals` made of grant datalog. -/
structure Rewritten where
  /-- The source, every `approve if` replaced. -/
  source : String
  /-- The indices of the policies written `approve`, as the scan counted them. -/
  approvals : List Nat
  /-- How many policies — `allow`, `deny` and `approve` — the scan counted. -/
  policies : Nat

/-- Rewrite the `approve if` policies of grant datalog into `effect if`.

Biscuit has two policy kinds, `allow` and `deny`, and its parser knows only those.  A third
effect is written `approve if …` and means "allow, once a person has said yes to this one
request" — so it is an `allow` to biscuit, and which `allow`s are approvals is recorded beside
it by index.  The datalog is scanned once, statement by statement, skipping strings and
comments, and every statement that begins with the word `approve` followed by whitespace and
`if` is rewritten to `effect if`, padded with spaces to the same length, so that a parse error
still points at the right offset.  A comment does not start a statement: only `;` does.

The scan's count is not what decides which policies are approvals (`approvalPolicies` does
that from what biscuit parsed); it is checked against it, and a grant on which they disagree
is refused. -/
def rewriteApprovals (source : String) (effect : String := "allow") : Rewritten := Id.run do
  let cs := source.toList.toArray
  let mut out : Array Char := #[]
  let mut i := 0
  let mut atStart := true
  let mut policyIndex := 0
  let mut approvals : Array Nat := #[]
  let startsAt (pos : Nat) (word : String) : Bool :=
    let w := word.toList
    (List.range w.length).all fun k => cs[pos + k]? == w[k]?
  let isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'
  -- `word` at `pos`, followed by whitespace and then `if` and a non-identifier character:
  -- where the `if` ends, if so.
  let policyWord (pos : Nat) (word : String) : Option Nat := Id.run do
    if !startsAt pos word then return none
    let mut j := pos + word.length
    if !(cs[j]?.map isSpace).getD false then return none
    for _ in [0:cs.size] do
      if (cs[j]?.map isSpace).getD false then j := j + 1 else break
    if !startsAt j "if" then return none
    match cs[j + 2]? with
    | some c => return if c.isAlphanum || c == '_' then none else some (j + 2)
    | none => return some (j + 2)
  let replacement := s!"{effect} if".toList.toArray
  for _ in [0:cs.size + 1] do
    if h : i < cs.size then
      let c := cs[i]
      if c == '"' then
        -- A string literal, escapes and all, copied as it is.
        atStart := false
        out := out.push c
        i := i + 1
        let mut escaped := false
        for _ in [0:cs.size] do
          if h' : i < cs.size then
            let d := cs[i]
            out := out.push d
            i := i + 1
            if escaped then escaped := false
            else if d == '\\' then escaped := true
            else if d == '"' then break
          else break
      else if c == '/' && cs[i + 1]? == some '/' then
        for _ in [0:cs.size] do
          if h' : i < cs.size then
            let d := cs[i]
            out := out.push d
            i := i + 1
            if d == '\n' then break
          else break
      else if c == '/' && cs[i + 1]? == some '*' then
        out := out.push '/' |>.push '*'
        i := i + 2
        for _ in [0:cs.size] do
          if h' : i < cs.size then
            if cs[i] == '*' && cs[i + 1]? == some '/' then
              out := out.push '*' |>.push '/'
              i := i + 2
              break
            out := out.push (cs[i]?.getD ' ')
            i := i + 1
          else break
      else if isSpace c then
        out := out.push c
        i := i + 1
      else if c == ';' then
        out := out.push c
        i := i + 1
        atStart := true
      else if atStart then
        atStart := false
        if let some stop := policyWord i "approve" then
          approvals := approvals.push policyIndex
          policyIndex := policyIndex + 1
          -- `effect if`, padded to the length of what it replaces.
          out := out ++ replacement ++ Array.replicate (stop - i - replacement.size) ' '
          i := stop
        else
          if (policyWord i "allow").isSome || (policyWord i "deny").isSome then
            policyIndex := policyIndex + 1
          out := out.push c
          i := i + 1
      else
        out := out.push c
        i := i + 1
    else break
  return { source := String.ofList out.toList, approvals := approvals.toList,
           policies := policyIndex }

/-- The datalog with its `approve if` policies written `allow if`, and the indices of those
policies as the scan counted them. -/
def markApprovals (source : String) : String × List Nat :=
  let r := rewriteApprovals source
  (r.source, r.approvals)

/-- Parse grant datalog with its `approve` policies, and say which policies they are.

Which policies are approvals is read from biscuit's own parse, not from the scan: the source is
parsed twice, once with every `approve` written `allow` and once written `deny`, and the
approvals are exactly the policies whose kind differs between the two.  Then whatever the scan
got wrong — a statement boundary, a comment, a count — it cannot make an `approve` into an
`allow`: a rewritten statement that is not a policy changes no policy's kind, and an `approve`
the scan missed is left as it is and does not parse.  The scan's own count is required to agree
all the same, and a grant on which anything disagrees is refused. -/
def approvalPolicies (source : String) : Except String (Parser.Source × List Nat) := do
  let asAllow := rewriteApprovals source "allow"
  let asDeny := rewriteApprovals source "deny"
  let parse (src : String) : Except String Parser.Source :=
    match Parser.parseAuthorizer src with
    | .ok r => pure r
    | .error e => throw s!"in the grant's datalog: {e}"
  let allowed ← parse asAllow.source
  let denied ← parse asDeny.source
  if allowed.policies.length != denied.policies.length then
    throw "the grant's `approve` policies could not be told apart from its others; refusing it"
  let mut approvals : Array Nat := #[]
  for ((a, d), k) in (allowed.policies.zip denied.policies).zipIdx do
    match a.kind, d.kind with
    | .allow, .deny => approvals := approvals.push k
    | .allow, .allow | .deny, .deny => pure ()
    | _, _ => throw s!"policy {k} reads differently as an approval; refusing the grant"
  if approvals.toList != asAllow.approvals || allowed.policies.length != asAllow.policies then
    throw s!"the grant's datalog has {allowed.policies.length} policies, {approvals.size} of them \
      `approve`, but reading it found {asAllow.policies} and {asAllow.approvals.length}; \
      refusing it rather than guess which policies wait for a person"
  return (allowed, approvals.toList)

/-- A grant. -/
structure Grant where
  /-- The name a token claims. -/
  name : String
  /-- The service whose manifest interprets the request. -/
  service : String
  /-- The credential this grant spends, or `none` for a grant that forwards
  without one.

  An anonymous grant is for requests the upstream would serve to anybody — a
  public clone, a release download — which should not be made on somebody's
  credential merely because a manifest claims the host.  It has to be asked for
  (`anonymous = true`): a grant whose `credential` was simply left out is a
  mistake, and reading it as anonymous would turn a typo into requests that go
  out unauthenticated without anybody having decided they should. -/
  credential : Option String
  /-- Which credential to spend on which resource, before the fallback above.

  A resource is what a request is *about* — `owner/repo` on GitHub, or `owner` for
  an organisation-level call — as the manifest names it (`Manifest.resources`).
  Each route lists resource patterns: `owner/repo` exactly, `owner/*` for an
  owner and everything under it, or `*`.  The most specific pattern that matches
  decides; between equally specific ones, the route written first.  -/
  routes : List CredentialRoute := []
  /-- Every credential this grant may spend: the fallback, the routes', and any
  named in `credentials`.  A `use_credential(name)` fact the grant's own rules
  derive is honoured only for a name on this list. -/
  spendable : List String := []
  /-- The longest a token naming this grant may live, in seconds. -/
  maxLifetime : Nat
  /-- Facts the grant asserts. -/
  facts : List Builder.Fact
  /-- Rules the grant adds. -/
  rules : List Builder.Rule
  /-- The conditions every request must satisfy. -/
  checks : List Builder.Check
  /-- The policies that decide. -/
  policies : List Builder.Policy
  /-- The indices into `policies` of those written `approve if`: a request one of them
  matches is held until a person approves it (`Kleis.Approval`), rather than forwarded. -/
  approvals : List Nat := []
  /-- Whether the credential provider should be asked to mint a narrowed
  credential, and with what arguments. -/
  narrow : Json
  /-- The SHA-256 of the source, hex, recorded with every decision. -/
  version : String
  /-- The source, kept so `kleis grant show` can print what was written rather
  than a re-rendering of it. -/
  source : String
  deriving Inhabited

/-- Read a grant from TOML source. -/
def Grant.ofToml (source : String) : Except String Grant := do
  let j ← Toml.parse source
  let name ← match j.str? "name" with
    | some n => pure n
    | none => throw "a grant needs a `name`"
  let service ← match j.str? "service" with
    | some s => pure s
    | none => throw "a grant needs a `service`"
  let credential ← match j.str? "credential", (j.bool? "anonymous").getD false with
    | some c, false => pure (some c)
    | none, true => pure none
    | some _, true => throw "a grant is either `anonymous` or names a `credential`, not both"
    | none, false => throw "a grant needs a `credential`, or `anonymous = true`"
  let maxLifetime ← match j.str? "max_lifetime" with
    | none => pure 86400
    | some d => match parseDuration? d with
      | some n => pure n
      | none => throw s!"`{d}` is not a duration"
  let (parsed, approvals) ← approvalPolicies ((j.str? "datalog").getD "")
  if parsed.policies.isEmpty then
    throw "a grant with no policy can never allow anything; add `allow if …`"
  let routes ← (j.arr? "credential_route").mapM fun r => do
    let resources := (r.arr? "resources").filterMap Json.asString?
    if resources.isEmpty then throw "a `credential_route` needs `resources`"
    match r.str? "credential", (r.bool? "anonymous").getD false with
    | some c, false => pure ({ resources, credential := some c } : CredentialRoute)
    | none, true => pure { resources, credential := none }
    | _, _ => throw "a `credential_route` names a `credential`, or is `anonymous = true`"
  let spendable := (credential.toList ++ routes.filterMap (·.credential)
    ++ (j.arr? "credentials").filterMap Json.asString?).eraseDups
  pure {
    name, service, credential, maxLifetime, routes, spendable
    facts := parsed.facts
    rules := parsed.rules
    checks := parsed.checks
    policies := parsed.policies
    approvals
    narrow := (j.field? "narrow").getD (.obj [])
    version := Bytes.toHex (Sha256.hash (Bytes.ofString source))
    source
  }

/-- Which credential a request is spent on, or `none` for none.  Decided after
the grant has allowed the request, and by the grant: the route for the most
specific resource pattern that matches, else a `use_credential` the grant's
rules derived — the first of them in the order of `spendable` — else the
fallback.

Routes come first because they are the operator's word on a resource: "the
`acme` repositories are reached with acme's token" should not be overridden by
a general rule that does not know about acme.  The derived choice is for what a
resource pattern cannot say, such as "whatever this job's upstream is". -/
def Grant.chooseCredential (g : Grant) (resources : List String) (derived : List String) :
    Option String :=
  let scored := g.routes.zipIdx.flatMap fun (route, i) =>
    resources.flatMap fun r => route.resources.filterMap fun p =>
      (resourceMatch p r).map fun s => (s, i, route.credential)
  let best := scored.foldl (init := none) fun acc (s, i, c) =>
    match acc with
    | none => some (s, i, c)
    | some (s', i', _) => if s > s' || (s == s' && i < i') then some (s, i, c) else acc
  match best with
  | some (_, _, c) => c
  | none =>
    match g.spendable.find? derived.contains with
    | some c => some c
    | none => g.credential

/-- The credential, as a person reads it in a listing. -/
def Grant.credentialLabel (g : Grant) : String := g.credential.getD "(anonymous)"

end Policy
end Kleis
