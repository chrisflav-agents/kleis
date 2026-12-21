import Kleis.Http.Message
import Kleis.Util.Json

/-!
# The normalized request

One type, from the interceptor down to the audit log.  Everything specific to
how the request arrived — which port it came in on, whether it was tunnelled
through a `CONNECT`, whether the target was absolute or origin-form — has been
resolved by the time a value of this type exists, so that no stage below the
interceptor has to know which interception mode is in use.

The body is a *prefix*.  A push is far larger than anything worth buffering, so
what is carried here is the leading bytes a decoder was given, together with
whether that is all of it.  A policy that needs more than the prefix has to say
so, and gets a refusal rather than an unbounded read.
-/

namespace Kleis
namespace Model

open LeanBiscuit (Bytes)

/-- A request, normalized. -/
structure Request where
  /-- The method, uppercased. -/
  method : String
  /-- `http` or `https`. -/
  scheme : String
  /-- The origin host, lowercased, without the port. -/
  host : String
  /-- The origin port, defaulted from the scheme. -/
  port : Nat
  /-- The path, percent-decoded once, without the query. -/
  path : String
  /-- The path split on `/`, with empty segments dropped. -/
  segments : Array String
  /-- The decoded query parameters, in order. -/
  query : Array (String × String)
  /-- The request headers, names lowercased. -/
  headers : Http.Headers
  /-- The leading bytes of the entity body. -/
  bodyPrefix : Bytes
  /-- Whether `bodyPrefix` is the whole body. -/
  bodyComplete : Bool
  /-- The declared body length, when the framing gave one. -/
  bodySize : Option Nat
  deriving Inhabited

/-- The `host:port` authority, omitting a default port. -/
def Request.authority (r : Request) : String :=
  if (r.scheme == "https" && r.port == 443) || (r.scheme == "http" && r.port == 80)
  then r.host else s!"{r.host}:{r.port}"

/-- The request target to send upstream: origin-form, path and query.

Rebuilt from the decoded segments, each percent-encoded again, rather than from
the decoded path.  The segments are what the policy matched on, so this is the
one way to be sure the origin is sent the same path; and a decoded path sent as
it is would put whatever `%0d%0a` decoded to into the request line — a second
request, smuggled onto the connection with the credential's headers after it. -/
def Request.originTarget (r : Request) : String :=
  let q :=
    if r.query.isEmpty then ""
    else "?" ++ "&".intercalate (r.query.toList.map fun (k, v) =>
      s!"{Str.percentEncode k}={Str.percentEncode v}")
  let p := "/" ++ "/".intercalate (r.segments.toList.map Str.percentEncode)
  let p := if r.path.endsWith "/" && r.path != "/" then p ++ "/" else p
  p ++ q

/-- The absolute URL, for logs and for deciding redirects. -/
def Request.url (r : Request) : String :=
  s!"{r.scheme}://{r.authority}{r.originTarget}"

/-- Is `host` made of visible ASCII only?  A NUL or other control character
would be cut off by the C resolver and TLS shims, so the name policy matched and
the name connected to would differ; every host read from a client passes this
before anything is decided on it. -/
def hostIsVisibleAscii (host : String) : Bool :=
  host.toList.all (fun (c : Char) => 0x21 ≤ c.toNat && c.toNat ≤ 0x7e)

/-- Header fields that ask an origin to act as if the request had another method.  Many
frameworks honour one or another of them on a `POST`, so a request routed and decided by its
method would be run as a different one: they are removed from every request, whatever service
it is for. -/
def methodOverrideHeaders : List String :=
  ["x-http-method-override", "x-http-method", "x-method-override"]

/-- Build a normalized request from a wire request and the authority the
connection established.

The target may be absolute (a proxied request), origin-form (a tunnelled one)
or authority-form; the `Host` field is the fallback and the tunnel's authority
is the last resort.  Where they disagree the *target* wins, because that is
what the client asked for and what the origin will route on. -/
def Request.ofWire (w : Http.Request) (scheme : String) (tunnel : Option (String × Nat))
    (bodyPrefix : Bytes) (bodyComplete : Bool) : Except String Request := do
  let (scheme, authority, target) ←
    if w.target.startsWith "http://" then
      let rest := Str.stripPrefix w.target "http://"
      match Str.splitOnce? rest "/" with
      | some (a, p) => pure ("http", a, "/" ++ p)
      | none => pure ("http", rest, "/")
    else if w.target.startsWith "https://" then
      let rest := Str.stripPrefix w.target "https://"
      match Str.splitOnce? rest "/" with
      | some (a, p) => pure ("https", a, "/" ++ p)
      | none => pure ("https", rest, "/")
    else
      let a ← match Http.Headers.find? w.headers "host", tunnel with
        | some h, _ => pure h
        | none, some (h, p) => pure s!"{h}:{p}"
        | none, none => throw "the request has no Host field and is not tunnelled"
      pure (scheme, a, w.target)
  let defaultPort := if scheme == "https" then 443 else 80
  let (host, port) := match Str.splitOnce? authority ":" with
    | some (h, p) => (h, p.toNat?.getD defaultPort)
    | none => (authority, defaultPort)
  let host := Str.toLowerAscii (Str.trim host)
  if host.isEmpty then throw "the request has an empty host"
  if !hostIsVisibleAscii host then
    throw "the request has a control or non-ASCII character in its host"
  -- Segments a route would match one way and an origin read another are refused
  -- outright: `..` and `.`, which an origin may resolve against the segments a
  -- route already matched (`/repos/mine/x/../../theirs`); a `/` or `\\` hidden
  -- in a segment as `%2F`, which makes one segment two; and control characters,
  -- which have no business in a path.
  let segments := Str.pathSegments target
  for seg in segments do
    if seg == "." || seg == ".." then throw "the path has a dot segment"
    if seg.any (fun c => c == '/' || c == '\\' || c.toNat < 0x20 || c.toNat == 0x7f) then
      throw "the path has an encoded separator or control character"
  pure {
    method := w.method
    scheme
    host
    port
    path := Str.percentDecode (Str.pathOnly target)
    segments
    query := Str.parseQuery target
    -- Without what the client's `Connection` named: those were for this hop, and
    -- stripping them here, before a credential or kleis's own framing is added,
    -- means nothing added later can be named away.  Without any method override either:
    -- the method decided on is the method the origin runs.
    headers := Http.Headers.removeAll (Http.stripConnectionNamed w.headers) methodOverrideHeaders
    bodyPrefix
    bodyComplete
    bodySize := match w.framing with | .length n => some n | _ => none
  }

/-- A response, normalized, for the response-side facts. -/
structure Response where
  /-- The status code. -/
  status : Nat
  /-- The response headers. -/
  headers : Http.Headers
  /-- The leading bytes of the entity body. -/
  bodyPrefix : Bytes
  /-- Whether `bodyPrefix` is the whole body. -/
  bodyComplete : Bool
  deriving Inhabited

end Model
end Kleis
