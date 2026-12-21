import Kleis.Service.Registry
import Kleis.Spec

/-!
# Narrowings

A narrowing takes away from a token, per service, in the words of the service's extension:

```
mail: only read, flag
caldav: only read
github: repositories leanprover/lean4, leanprover-community/batteries
services: mail, caldav, github
```

`services:` confines the token to the services it names: a request to any other service is
refused (`reject if request_service($s), !["mail", "caldav"].contains($s);`). Passthrough hosts
belong to no service and are not affected.

`only` is compiled into two `reject if`s per service:

```
reject if request_service("mail"), operation($op), !["list_mailboxes", …, "set_flags"].contains($op);
reject if request_service("mail"), request_lacks("operation");
```

The second refuses a request a route matched but gave no operation, which the first has nothing
to test on. A group that refuses some requests of an operation it names (`Service.Extension.Group`'s
`refuse`) adds a third, unless another name on the line admits the operation without it:

```
reject if request_service("github"), operation("graphql"), graphql_operation($t), $t != "query";
```

`repositories` confines a service's requests to the repositories it names, and refuses its
requests about no repository at all (`GET /user`, a search, a GraphQL query), so that the
narrowing cannot be stepped around by a request that names none:

```
reject if request_service("github"), repository($o, $r),
  !($o + "/" + $r).matches("^[lL][eE]…[4]$|^[lL][eE]…[sS]$");
reject if request_service("github"), request_lacks("repository");
```

GitHub reads owner and repository names without regard to case, and so does the narrowing: each
letter is matched in either case and every other character as a one-character class, anchored.
Datalog cannot ask whether a fact is absent, so the second reject reads a fact kleis asserts for
each of a manifest's `resources` predicates a request has no fact under
(`Service.Manifest.lacking`). The form is refused for a service on whose manifest the two could
not be enforced (`unconfinable`): one whose routes never emit `repository`; whose `resources` do
not include it (they are `["repository"]` when the manifest sets none, and `lacking` reads the
same list); a route of which emits it with other than two string terms; or which states it as a
static fact or derives it by a rule, neither of which `lacking` sees.

GitHub serves objects and archives across a whole fork network: through one repository,
`archive/<sha>` or a fetch's `want <oid>` can return the commits of another in its network. So a
list must never name a fork of a repository the token must not reach, nor the repository such a
fork was made from.

A reject and not a `check if`: a token's checks are also evaluated where there is no request at
all — at the daemon's own endpoints, for a passthrough tunnel (`Proxy.tokenHolds`) — and a
`check if request_service(…)` would fail there, locking a narrowed token out of its own card. A
reject fires only on a request to the service it names, and leaves everything else alone.

A narrowing only adds checks, so it can only refuse, and several accumulate as an intersection:
`github: only fetch` with `github: repositories a/b` lets through fetches of `a/b` alone. Groups
are expanded when it is compiled; a spec edited afterwards does not change it.
-/

namespace Kleis
namespace Narrow

open LeanBiscuit

/-- An owner GitHub would accept: letters, digits and hyphens, not beginning with a hyphen, at
most 39 characters. -/
private def validOwner (o : String) : Bool :=
  0 < o.length && o.length ≤ 39 && !o.startsWith "-"
    && o.all fun c => c.isAlphanum || c == '-'

/-- A repository name GitHub would accept: letters, digits, `.`, `_` and `-`, at most 100
characters, neither `.` nor `..`. -/
private def validRepo (r : String) : Bool :=
  0 < r.length && r.length ≤ 100 && r != "." && r != ".."
    && r.all fun c => c.isAlphanum || c == '.' || c == '_' || c == '-'

/-- A regular expression matching exactly `s` without regard to case: each letter as `[xX]`,
every other character as a one-character class, anchored at both ends. -/
def anyCase (s : String) : String :=
  let cls (c : Char) : String :=
    if c.toLower != c.toUpper then s!"[{c.toLower}{c.toUpper}]" else s!"[{c}]"
  "^" ++ String.join (s.toList.map cls) ++ "$"

/-- Is a term of a route's `repository` template sure to be a string once substituted: a string,
or a variable bound to a path segment, a header, a query parameter, the method, host or path? A
body capture may be any type, and `$o + "/" + $r` over an integer is an evaluation error, which
refuses the request: a manifest that could emit one is refused here instead, where it is seen. -/
private def stringTerm (rt : Facts.Route) : Builder.Term → Bool
  | .str _ => true
  | .variable v =>
    rt.pattern.segments.any (fun s => match s with
      | .capture n .str _ => n == v
      | .rest n => n == v
      | _ => false)
    || rt.captures.any fun (n, src) => n == v && match src with
      | .body _ => false
      | _ => true
  | _ => false

/-- Why a narrowing to repositories could not be enforced on this manifest, if it could not.

Both rejects rest on what the routes emit. The first unifies only with `repository($o, $r)` of
two strings. The second reads `request_lacks("repository")`, which `Manifest.lacking` asserts
from the facts the routes contribute, and only for the manifest's `resources` (`["repository"]`
when the manifest sets none). So every `repository` a route emits must be of two strings — one
of another shape would count as a repository for `lacking` and pass the first reject — and none
may come from elsewhere: a static fact would be on every request, and one a rule derives is not
seen by `lacking`, which would refuse every request to the service. -/
private def unconfinable (m : Service.Manifest) : Option String :=
  let emitted := m.routes.flatMap fun rt =>
    (rt.emit.filter (·.predicate.name == "repository")).map (rt, ·)
  if emitted.isEmpty then some "its routes say of no request what repository it is about"
  else if !m.resourceNames.contains "repository" then
    some "its manifest's `resources` do not include `repository`"
  else if emitted.any (fun (rt, f) =>
      f.predicate.terms.length != 2 || !f.predicate.terms.all (stringTerm rt)) then
    some "a route emits `repository` with other than an owner and a name, both strings"
  else if m.facts.any (·.predicate.name == "repository") then
    some "its manifest states `repository` of every request"
  else if m.rules.any (·.head.name == "repository") then
    some "its manifest derives `repository` by a rule"
  else none

/-- Compile `svc: repositories owner/name, owner/name` to its two rejects. -/
private def repositories (manifest : Service.Manifest) (svc rest : String) :
    Except String String := do
  let names := (rest.splitOn ",").map Str.trim |>.filter (!·.isEmpty)
  if names.isEmpty then throw s!"the narrowing of `{svc}` names no repository"
  for n in names do
    match n.splitOn "/" with
    | [o, r] =>
      if !validOwner o then throw s!"`{n}`: `{o}` is not an owner GitHub allows"
      if !validRepo r then throw s!"`{n}`: `{r}` is not a repository name"
      if (Str.toLowerAscii r).endsWith ".git" then
        throw s!"`{n}`: name the repository without `.git`"
    | _ => throw s!"a repository is `owner/name`, not `{n}`"
  if let some e := unconfinable manifest then
    throw s!"`{svc}` cannot be narrowed to repositories: {e}"
  let lowered := (names.map Str.toLowerAscii).eraseDups
  let pattern := "|".intercalate (lowered.map anyCase)
  let q := Spec.quote svc
  return s!"reject if request_service({q}), repository($o, $r), " ++
    s!"!($o + \"/\" + $r).matches({Spec.quote pattern});\n" ++
    s!"reject if request_service({q}), request_lacks(\"repository\");"

/-- Compile one narrowing line to the datalog of its reject. -/
def toDatalog (registry : Service.Registry) (line : String) : Except String String := do
  let some (svc, rest) := Str.splitOnce? line ":"
    | throw s!"a narrowing is `service: only op, op`, not `{line}`"
  let svc := Str.trim svc
  let rest := Str.trim rest
  -- `services: zulip, mail` confines the token to those services: a request to any other is
  -- refused, whatever its spec or grants reach. Passthrough is not a service and is unaffected.
  if svc == "services" then
    let names := (rest.splitOn ",").map Str.trim |>.filter (!·.isEmpty)
    if names.isEmpty then throw "`services:` names at least one service"
    for n in names do
      if (registry.manifest? n).isNone then throw s!"`{n}` is not a service kleis knows"
    let list := Spec.Value.render (.list (names.eraseDups.map .str))
    return s!"reject if request_service($s), !{list}.contains($s);"
  let some manifest := registry.manifest? svc
    | throw s!"`{svc}` is not a service kleis knows"
  if rest == "repositories" || rest.startsWith "repositories " then
    return (← repositories manifest svc (Str.stripPrefix rest "repositories"))
  if !rest.startsWith "only " then
    throw s!"a narrowing says `only` or `repositories`: `{svc}: only read`"
  let names := ((Str.stripPrefix rest "only ").splitOn ",").map Str.trim |>.filter (!·.isEmpty)
  if names.isEmpty then throw s!"the narrowing of `{svc}` names no operation"
  let ops := Service.Manifest.operations manifest
  let ext := registry.extension? svc
  -- Each operation a name admits, with what the name refuses of it (a group's `refuse`).
  let mut admitted : List (String × Option String) := []
  for n in names do
    let expanded := match ext with
      | some e => e.expand ops n
      | none => if ops.contains n then some [n] else none
    match expanded with
    | some os =>
      let refuse := (ext.bind fun e => (e.groups.find? (·.name == n)).map (·.refuse)).getD []
      admitted := admitted ++ os.map fun op => (op, (refuse.find? (·.1 == op)).map (·.2))
    | none => throw s!"`{n}` is neither an operation of `{svc}` nor a group it defines"
  let allowed := (admitted.map (·.1)).eraseDups
  let list := Spec.Value.render (.list (allowed.map .str))
  let q := Spec.quote svc
  -- And a request a route matched without saying what operation it is: the first reject has
  -- no `operation` to test on it (`Service.Manifest.lacking`).
  let mut out := s!"reject if request_service({q}), operation($op), !{list}.contains($op);\n"
    ++ s!"reject if request_service({q}), request_lacks(\"operation\");"
  -- What a group refuses of an operation it names (`github: only read` admits GraphQL queries,
  -- not mutations), unless another name on the line admits the operation without that refusal.
  let mut emitted : List (String × String) := []
  for (op, refuse) in admitted do
    if let some b := refuse then
      if admitted.all (fun (op', r') => op' != op || r' == some b) && !emitted.contains (op, b) then
        emitted := emitted ++ [(op, b)]
        out := out ++ s!"\nreject if request_service({q}), operation({Spec.quote op}), {b};"
  pure out

/-- Compile narrowings to checks. -/
def compile (registry : Service.Registry) (lines : List String) :
    Except String (List Builder.Check) := do
  let mut checks : List Builder.Check := []
  for l in lines do
    let src ← toDatalog registry l
    match Parser.parseBlock src with
    | .ok b => checks := checks ++ b.checks
    | .error e => throw s!"the narrowing `{l}` did not compile: {e}"
  pure checks

end Narrow
end Kleis
