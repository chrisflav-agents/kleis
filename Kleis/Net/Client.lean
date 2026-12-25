import Kleis.Net.Socket
import Kleis.Net.TlsStream
import Kleis.Http.Reader
import Kleis.Http.Writer
import Kleis.Http.Chunked

/-!
# An HTTP client

For the daemon's own outbound calls — refreshing an OAuth token, minting a
GitHub App installation token — and for the proxy's connection to the origin.

It is built on the same reader and writer as the proxy, which is the point: a
framing bug shows up in both halves at once rather than lurking in whichever
one is tested less.

Redirects are *not* followed here.  The proxy re-authorizes each hop and
re-checks the credential's host binding, so following a redirect silently is
exactly the behaviour that must not exist in the layer underneath.
-/

namespace Kleis
namespace Net

open LeanBiscuit (Bytes)

/-- A response with its body in hand. -/
structure Fetched where
  /-- The status code. -/
  status : Nat
  /-- The header fields. -/
  headers : Http.Headers
  /-- The entity body. -/
  body : Bytes
  deriving Inhabited

/-- The body as text. -/
def Fetched.text (f : Fetched) : String := Bytes.toStringLossy f.body

/-- Read a complete response from a stream, buffering the body.

Only for the daemon's own calls, where the bodies are small JSON documents.
The proxy never uses this: it streams. -/
def readResponse (s : Stream) (method : String) (maxBody : Nat) : IO Fetched := do
  let rec readHead (buf : Bytes) (searched fuel : Nat) : IO (Http.Response × Bytes) := do
    match fuel with
    | 0 => throw (IO.userError "the response head never ended")
    | fuel + 1 =>
      match Http.readResponse buf method {} (Http.resumeHeadSearch searched) with
      | .done r consumed => pure (r, Bytes.drop buf consumed)
      | .error e => throw (IO.userError s!"malformed response: {e}")
      | .need => do
        let chunk ← s.read 65536
        if chunk.size == 0 then throw (IO.userError "the connection closed mid-response")
        readHead (buf ++ chunk) buf.size fuel
  let (response, rest) ← readHead ByteArray.empty 0 4096
  -- Read until the predicate says there is enough, or the peer stops.
  let drain (acc : Bytes) (enough : Bytes → Bool) : IO Bytes := do
    let rec go (acc : Bytes) (fuel : Nat) : IO Bytes := do
      if enough acc then return acc
      match fuel with
      | 0 => return acc
      | fuel + 1 => do
        let chunk ← s.read 65536
        if chunk.size == 0 then return acc
        go (acc ++ chunk) fuel
    go acc 100000
  let body ← match response.framing with
    | .empty => pure ByteArray.empty
    | .length n => do
      let full ← drain rest (fun b => b.size ≥ min n maxBody)
      pure (Bytes.take full (min n maxBody))
    | .chunked => do
      let full ← drain rest fun b =>
        match Http.Chunked.scan b with
        | .done _ => true
        | .error _ => true
        | .need => b.size ≥ maxBody
      match Http.Chunked.decode full maxBody with
      | .done body _ _ => pure body
      | .error e => throw (IO.userError s!"malformed chunked body: {e}")
      | .need => throw (IO.userError "the chunked body never ended")
    | .untilClose => drain rest (fun b => b.size ≥ maxBody)
  return { status := response.status, headers := response.headers, body }

/-- Open a connection to an origin, wrapping it in TLS when the scheme calls
for it. -/
def openOrigin (clientCtx : Tls.Context) (scheme host : String) (port : UInt16)
    (allow : Option (Std.Net.SocketAddress → Bool) := none) (idleSeconds : Nat := 0)
    (closeGraceSeconds : Nat := 5) : IO Stream := do
  let raw ← match allow with
    | some a => Tcp.connectChecked host port a idleSeconds closeGraceSeconds
    | none => Tcp.connect host port idleSeconds closeGraceSeconds
  if scheme != "https" then return raw
  -- A handshake that fails — a certificate that does not verify, an origin that does
  -- not speak TLS — leaves the connection to whoever opened it, which here is nobody.
  try tlsClient clientCtx raw host
  catch e => raw.close; throw e

/-- Where a URL the daemon calls itself points: scheme, authority, host, port and target.

These calls carry secrets — a refresh token, a client secret, a GitHub App's signed token —
so the URL must be `https`.  Plain `http` is accepted only to a loopback host, and only when
`plainLoopback` says so (`KLEIS_FETCH_PLAIN_LOOPBACK=1`), for a test against a local
stand-in. -/
def fetchTarget? (url : String) (plainLoopback : Bool := false) :
    Except String (String × String × String × Nat × String) := do
  let (scheme, rest) ←
    if url.startsWith "https://" then pure ("https", Str.stripPrefix url "https://")
    else if url.startsWith "http://" then pure ("http", Str.stripPrefix url "http://")
    else throw s!"`{url}` is not an https URL"
  let (authority, target) := match Str.splitOnce? rest "/" with
    | some (a, p) => (a, "/" ++ p)
    | none => (rest, "/")
  let defaultPort := if scheme == "https" then 443 else 80
  let (host, port) ← if authority.startsWith "[" then
      match Str.splitOnce? (Str.stripPrefix authority "[") "]" with
      | some (h, "") => pure (h, some defaultPort)
      | some (h, p) => pure (h, if p.startsWith ":" then (Str.stripPrefix p ":").toNat? else none)
      | none => throw s!"`{url}` has a malformed host"
    else match Str.splitOnce? authority ":" with
      | some (h, p) => pure (h, p.toNat?)
      | none => pure (authority, some defaultPort)
  let some port := port | throw s!"`{url}` has a malformed port"
  if host.isEmpty || port == 0 || port > 65535 then throw s!"`{url}` has no usable host and port"
  if host.any fun (c : Char) => c.toNat ≤ 0x20 || c.toNat ≥ 0x7f || "@\\?#".contains c then
    throw s!"`{url}` has a malformed host"
  -- The path goes into the request line as it is: a space would end the target there,
  -- and a CR or LF the line.
  if !Http.isRequestTarget target then
    throw s!"`{url}` has a space or control character in its path"
  if scheme == "http" then
    let loopback := ["localhost", "127.0.0.1", "::1"].contains host.toLower
    if !(plainLoopback && loopback) then
      throw s!"`{url}` is not https: a secret is never sent in the clear"
  return (scheme, authority, host, port, target)

/-- Make one request and read the response.  The URL must be https (`fetchTarget?`). -/
def fetch (clientCtx : Tls.Context) (method url : String)
    (headers : Http.Headers := #[]) (body : Bytes := ByteArray.empty)
    (maxBody : Nat := 1048576) (idleSeconds : Nat := 60) : IO Fetched := do
  let plainLoopback := (← IO.getEnv "KLEIS_FETCH_PLAIN_LOOPBACK") == some "1"
  let (scheme, authority, host, port, target) ← match fetchTarget? url plainLoopback with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  let stream ← openOrigin clientCtx scheme host (UInt16.ofNat port) (idleSeconds := idleSeconds)
  try
    let headers := headers
      |> (Http.Headers.set · "host" authority)
      |> (Http.Headers.set · "connection" "close")
      |> (fun h => if body.size == 0 then h
                   else Http.Headers.set h "content-length" (toString body.size))
    let head ← match Http.writeRequest
        { method := method.toUpper, target, version := "HTTP/1.1", headers
          framing := if body.size == 0 then .empty else .length body.size } with
      | .ok head => pure head
      | .error e => throw (IO.userError s!"refusing to send a request to `{host}`: {e}")
    stream.write (head ++ body)
    let response ← readResponse stream method.toUpper maxBody
    stream.close
    return response
  catch e =>
    stream.close
    throw e

end Net
end Kleis
