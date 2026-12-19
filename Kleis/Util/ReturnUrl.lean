import Kleis.Util.Str

/-!
# Where an approver goes back to

Whatever sent the approver to the approval page — an inbox that lists held requests — may ask
to be returned to: `/.kleis/approve/<id>?return=<url>`.  The page follows that URL only if its
origin is one the operator listed (`approvals.return_origins`); anything else is ignored, so the
page never sends a browser somewhere a link's author chose.

The check is strict and textual, with no URL parser to disagree with the browser's:

- the scheme is `https`, written `https://`;
- the authority has no userinfo (`@`), is only a host name or address and a port, and its
  lowercase form, with a `:443` dropped, is exactly one of the listed origins;
- no character is a space, a control character, a backslash or outside ASCII — browsers strip
  or reinterpret those, and what kleis checked would not be where the browser goes.

What follows the authority (path and query) is kept as written; a fragment is dropped, since
the page writes its own (`#approval=<id>:<status>`).
-/

namespace Kleis
namespace ReturnUrl

/-- May this character appear in a return URL at all? -/
private def plainChar (c : Char) : Bool :=
  c.toNat > 0x20 && c.toNat < 0x7f && c != '\\'

/-- May this character appear in a host and port? -/
private def hostChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '.' || c == '-' || c == ':' ||
    c == '[' || c == ']'

/-- Split `https://<authority><rest>` into its normalized origin and the rest, the fragment
dropped; `none` unless it is a plain `https` URL with no userinfo. -/
def split? (url : String) : Option (String × String) := do
  if url.isEmpty || !url.toList.all plainChar then none
  let scheme := "https://"
  if Str.toLowerAscii (url.take scheme.length).toString != scheme then none
  let afterScheme := (url.drop scheme.length).toString
  let authority := String.ofList (afterScheme.toList.takeWhile fun c =>
    c != '/' && c != '?' && c != '#')
  if authority.isEmpty || authority.contains '@' then none
  let host := Str.stripSuffix (Str.toLowerAscii authority) ":443"
  if host.isEmpty || host.startsWith ":" || !host.toList.all hostChar then none
  let rest := (afterScheme.drop authority.length).toString
  let rest := (rest.splitOn "#").headD rest
  pure (scheme ++ host, rest)

/-- The normalized form of an origin as written in the configuration
(`https://inbox.example.org`, a trailing `/` allowed), or `none` if it is not a bare `https`
origin. -/
def origin? (s : String) : Option String := do
  let (origin, rest) ← split? s
  if rest.isEmpty || rest == "/" then pure origin else none

/-- The URL to return to, if `url` is one whose origin is among `allowed` (normalized, as
`origin?` gives them); its fragment dropped. -/
def accept? (allowed : List String) (url : String) : Option String := do
  let (origin, rest) ← split? url
  if allowed.contains origin then pure (origin ++ rest) else none

/-- The return URL from a request target's `return` query parameter, if it is acceptable.
A parameter given twice is ignored altogether. -/
def ofTarget? (allowed : List String) (target : String) : Option String :=
  if allowed.isEmpty then none else
  match (Str.parseQuery target).toList.filter (·.1 == "return") with
  | [(_, url)] => accept? allowed url
  | _ => none

/-- The URL to return to with the outcome for an approval: `#approval=<id>:<status>`. -/
def withOutcome (url id status : String) : String :=
  s!"{url}#approval={Str.percentEncode id}:{Str.percentEncode status}"

/-- What a "Back to …" link names: the host. -/
def label (url : String) : String :=
  match split? url with
  | some (origin, _) => Str.stripPrefix origin "https://"
  | none => url

end ReturnUrl
end Kleis
