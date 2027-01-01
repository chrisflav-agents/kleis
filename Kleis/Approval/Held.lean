import Kleis.Approval.Binding

/-!
# A held request

What kleis keeps of a request an `approve` policy held: the request itself, exactly — method,
scheme, host, port, path, query, the headers it would forward and the whole body — the token
that made it, so that it can be decided again when it is approved, and where it stands.

```
pending ──tap: approve──▶ approved ──sent──▶ executed   (the origin's answer kept)
   │                         └──────────────▶ failed     (refused when decided again, or the
   │                                                       origin could not be reached)
   ├──tap: deny────────────▶ denied
   ├──the bearer withdraws─▶ withdrawn
   ├──its token is revoked,─▶ withdrawn  (the reason in `result.error`)
   │  or past its expiry
   └──ttl passes───────────▶ expired
```

A request held by a token with an identity (`Token.ownIdentity?`) is bound to the identity and
the grant, not to the token: it survives the token's rotation, and waits until its own expiry
while any token of the identity is valid.  When it is approved it is decided again as the
identity's current token would decide it, under the grant as it is then.  A request whose token
has no identity is bound to the token.  Once nothing could send it — the token revoked or past
its own expiry, and, for one bound to an identity, no other token of the identity valid — it
does not wait for anyone: it is `withdrawn`, with why as its result's error, the first time
anything looks at it (`Kleis.Approval.Store.voidIfDead`).  So is one whose token was revoked as
compromised (`Kleis.Token.revokeCompromised`), whichever other token of its identity is valid.

`approved` is written *before* the request is sent, under the daemon's approval lock, and
nothing moves a record out of `pending` twice; so a request is sent at most once, however many
taps race for it.  A daemon that stops between `approved` and the answer leaves the record
`approved`, and on its next start marks it `failed` with the reason — whether the origin acted
on it is then unknown, and saying so is better than sending it again.

The record is JSON, one file per approval, owner-only (`Kleis.Approval.Store`).
-/

namespace Kleis
namespace Approval

open LeanBiscuit

/-- Where a held request stands. -/
inductive Status where
  | pending
  | approved
  | executed
  | failed
  | denied
  | withdrawn
  | expired
  deriving BEq, Repr, Inhabited

/-- The status's name. -/
def Status.name : Status → String
  | .pending => "pending"
  | .approved => "approved"
  | .executed => "executed"
  | .failed => "failed"
  | .denied => "denied"
  | .withdrawn => "withdrawn"
  | .expired => "expired"

/-- Read a status's name. -/
def Status.ofName? : String → Option Status
  | "pending" => some .pending
  | "approved" => some .approved
  | "executed" => some .executed
  | "failed" => some .failed
  | "denied" => some .denied
  | "withdrawn" => some .withdrawn
  | "expired" => some .expired
  | _ => none

/-- Whether nothing more will happen to a record in this status. -/
def Status.final (s : Status) : Bool := s != .pending && s != .approved

/-- What the origin answered, once an approved request was sent. -/
structure Result where
  /-- The origin's status, if it answered. -/
  status : Option Nat := none
  /-- Its headers. -/
  headers : Array (String × String) := #[]
  /-- Its body, up to `approvals.max_result`. -/
  body : Bytes := ByteArray.empty
  /-- Whether the body was longer than what is kept. -/
  truncated : Bool := false
  /-- Why there is no answer, or why the request was not sent after all. -/
  error : Option String := none
  deriving Inhabited

/-- A held request. -/
structure Held where
  /-- The approval id: 16 random bytes, hex.  Unguessable, because the approval page is
  reached by it. -/
  id : String
  /-- The proxy's request id, as the bearer's refusal quoted it. -/
  requestId : String
  /-- When it was held, and when it expires, seconds since the epoch. -/
  created : Nat
  expires : Nat
  /-- Where it stands. -/
  status : Status
  /-- The service and the grant whose `approve` policy held it, and that policy's index. -/
  service : String
  grant : String
  policy : Nat
  /-- The credential the grant chose, by name, for the page. -/
  credential : Option String
  /-- The bearer's token, printed.  Kept so that an approved request is decided again, as the
  token stands then — or, once it is revoked or expired, as its identity's current token would
  decide it (`identity`); without a valid token of either, it is not sent. -/
  token : String
  /-- The token's revocation ids, one per block, in order.  All of them tell whose request
  this is, for polling and withdrawing: the authority block alone would not, since tokens
  derived from one parent (`/.kleis/v1/derive`) share it. -/
  revocationIds : List String
  /-- The bearer, as the token names it, for the page. -/
  bearer : String
  /-- The client's address. -/
  clientIp : String
  /-- The request, with the whole body. -/
  request : Model.Request
  /-- `digest request`, hex: what a tap must sign. -/
  digest : String
  /-- Who decided, when, with which key, and how. -/
  decidedBy : Option String := none
  decidedKey : Option String := none
  decidedAt : Option Nat := none
  /-- What came of it. -/
  result : Option Result := none
  /-- When the token stops working by its own expiry checks (`Token.expiryOf?`), if it says. -/
  tokenExpires : Option Nat := none
  /-- The token's identity (`Token.ownIdentity?`): a digest of its authority block, the same for
  every token issued alike — `none` if the token was attenuated or its bearer unnamed.  What the
  request is bound to: it outlives the token while another token of the identity is valid, and
  an unattenuated token of the same identity sees it too, so that a bearer whose token was
  rotated still finds what its earlier token asked for. -/
  identity : Option String := none
  deriving Inhabited

/-- Whether a token is the one that made this request, or an attenuation of it: a token's
blocks are its parent's followed by its own, so the holder's revocation ids are a prefix of
the caller's exactly when the caller is the holder or was attenuated from it.  A sibling — a
token derived from the same parent — shares the authority block and differs after it. -/
def holds (holder caller : List String) : Bool :=
  !holder.isEmpty && holder.isPrefixOf caller

/-- Who asks about a held request: a token's revocation ids, and its identity
(`Token.ownIdentity?`) when it is unattenuated, a single block.  A token derived from another
(`/.kleis/v1/derive`) shares its parent's authority block, and so its identity, and must still
not see a sibling's requests, nor its parent its own: identities match only between unattenuated
tokens. -/
structure Caller where
  revocationIds : List String
  identity : Option String := none

/-- Whether a caller may see and withdraw a request held for a token with these revocation ids
and this identity: it is that token or an attenuation of it (`holds`), or both are unattenuated
tokens of the same identity — the same bearer's token issued alike, before or after. -/
def Caller.sees (c : Caller) (revocationIds : List String) (identity : Option String) : Bool :=
  holds revocationIds c.revocationIds || (identity.isSome && identity == c.identity)

/-- Whether a caller is the token that made a request with these revocation ids, or an
attenuation of it (`holds`) — not only of the same identity.  Only such a caller is shown what
the origin sent back (`Held.statusJson`): the identity is the bearer's name, and a name is only as distinct
as whoever issued it kept it. -/
def Caller.holdsDirectly (c : Caller) (revocationIds : List String) : Bool :=
  holds revocationIds c.revocationIds

/-- Whether a caller may see and withdraw this request (`Caller.sees`). -/
def Held.ownedBy (h : Held) (c : Caller) : Bool := c.sees h.revocationIds h.identity

/-- Whether its time has passed. -/
def Held.expiredAt (h : Held) (now : Nat) : Bool := now ≥ h.expires

private def headersToJson (hs : Array (String × String)) : Json :=
  .arr (hs.toList.map fun (k, v) => .arr [.str k, .str v])

private def headersOfJson (j : Option Json) : Array (String × String) :=
  match j with
  | some (.arr items) => items.toArray.filterMap fun
      | .arr [.str k, .str v] => some (k, v)
      | _ => none
  | _ => #[]

private def numOpt : Option Nat → Json
  | some n => .num (toString n)
  | none => .null

private def strOpt : Option String → Json
  | some s => .str s
  | none => .null

/-- The request, as JSON. -/
def requestToJson (r : Model.Request) : Json :=
  .obj [("method", .str r.method), ("scheme", .str r.scheme), ("host", .str r.host),
        ("port", .num (toString r.port)), ("path", .str r.path),
        ("segments", .arr (r.segments.toList.map Json.str)),
        ("query", headersToJson r.query),
        ("headers", headersToJson r.headers),
        ("body", .str (Base64.encode r.bodyPrefix))]

/-- The request, read back.  The body is whole: a held request always is. -/
def requestOfJson (j : Json) : Except String Model.Request := do
  let s (k : String) : Except String String :=
    match j.str? k with
    | some v => pure v
    | none => throw s!"the held request has no `{k}`"
  let body ← match j.str? "body" >>= Base64.decode? with
    | some b => pure b
    | none => throw "the held request's body is not base64"
  pure { method := ← s "method", scheme := ← s "scheme", host := ← s "host"
         port := ((j.int? "port").getD 0).toNat, path := ← s "path"
         segments := ((j.arr? "segments").filterMap Json.asString?).toArray
         query := headersOfJson (j.field? "query")
         headers := headersOfJson (j.field? "headers")
         bodyPrefix := body, bodyComplete := true, bodySize := some body.size }

/-- A result, as JSON.  `full` includes the headers and body, for the bearer; without it, only
the status and the error, for listings. -/
def Result.toJson (r : Result) (full : Bool := true) : Json :=
  .obj ([("status", numOpt r.status), ("error", strOpt r.error)] ++
    if full then
      [("headers", headersToJson r.headers),
       ("body", .str (Base64.encode r.body)),
       ("body_text", match String.fromUTF8? r.body with
          | some t => .str t
          | none => .null),
       ("truncated", .bool r.truncated)]
    else [])

/-- A result, read back. -/
def Result.ofJson (j : Json) : Result :=
  { status := (j.int? "status").map (·.toNat)
    headers := headersOfJson (j.field? "headers")
    body := ((j.str? "body") >>= Base64.decode?).getD ByteArray.empty
    truncated := (j.bool? "truncated").getD false
    error := j.str? "error" }

/-- The record, as it is stored. -/
def Held.toJson (h : Held) : Json :=
  .obj [("id", .str h.id), ("request_id", .str h.requestId),
        ("created", .num (toString h.created)), ("expires", .num (toString h.expires)),
        ("status", .str h.status.name), ("service", .str h.service), ("grant", .str h.grant),
        ("policy", .num (toString h.policy)), ("credential", strOpt h.credential),
        -- The token is kept while the request may still be sent, to decide it again as the
        -- token then stands; once nothing more can happen to it, it is not kept at all.
        ("token", .str (if h.status.final then "" else h.token)), ("revocation_ids", .arr (h.revocationIds.map Json.str)),
        ("bearer", .str h.bearer), ("client_ip", .str h.clientIp),
        ("request", requestToJson h.request), ("digest", .str h.digest),
        ("decided_by", strOpt h.decidedBy), ("decided_key", strOpt h.decidedKey),
        ("decided_at", numOpt h.decidedAt),
        ("result", match h.result with | some r => r.toJson | none => .null),
        ("token_expires", numOpt h.tokenExpires), ("identity", strOpt h.identity)]

/-- The record, read back. -/
def Held.ofJson (j : Json) : Except String Held := do
  let s (k : String) : Except String String :=
    match j.str? k with
    | some v => pure v
    | none => throw s!"the approval record has no `{k}`"
  let n (k : String) : Nat := ((j.int? k).getD 0).toNat
  let some status := (j.str? "status") >>= Status.ofName?
    | throw "the approval record has no valid `status`"
  let some rj := j.field? "request" | throw "the approval record has no `request`"
  pure { id := ← s "id", requestId := ← s "request_id", created := n "created"
         expires := n "expires", status, service := ← s "service", grant := ← s "grant"
         policy := n "policy", credential := j.str? "credential", token := ← s "token"
         revocationIds := (j.arr? "revocation_ids").filterMap Json.asString?
         bearer := (j.str? "bearer").getD "", clientIp := (j.str? "client_ip").getD ""
         request := ← requestOfJson rj, digest := ← s "digest"
         decidedBy := j.str? "decided_by", decidedKey := j.str? "decided_key"
         decidedAt := (j.int? "decided_at").map (·.toNat)
         result := match j.field? "result" with
           | some (.obj fs) => some (Result.ofJson (.obj fs))
           | _ => none
         tokenExpires := (j.int? "token_expires").map (·.toNat)
         identity := j.str? "identity" }

/-- What the bearer is told when polling: where it stands and, once sent, what came back —
never the token, nor the request it already has.  Without `withResult` (a caller that sees the
request only by its identity, not as `Caller.holdsDirectly`), what the origin sent back is left
out — its headers and body — and only the result's status and error are told. -/
def Held.statusJson (h : Held) (pollUrl pageUrl : String) (withResult : Bool := true) : Json :=
  .obj [("id", .str h.id), ("status", .str h.status.name),
        ("created", .num (toString h.created)), ("expires", .num (toString h.expires)),
        ("method", .str h.request.method), ("url", .str h.request.url),
        ("digest", .str h.digest), ("grant", .str h.grant),
        ("decided_by", strOpt h.decidedBy), ("decided_at", numOpt h.decidedAt),
        ("poll", .str pollUrl), ("approval_page", .str pageUrl),
        ("result", match h.result with | some r => r.toJson withResult | none => .null)]

/-! ## What the approver reads

A summary is rendered from the stored request and nothing else — not from anything the bearer
says about it — so what the approver reads is what the tap approves. -/

/-- Headers that only frame the message, and are not shown: the rest — whatever the bearer
chose — is sent as it is, so it is shown as it is.  Compared without regard to case. -/
def framingHeaders : List String :=
  ["content-length", "transfer-encoding", "connection", "keep-alive", "te", "expect",
   "proxy-connection", "upgrade", "trailer"]

/-- One line of a summary: a label and what it says, entry by entry. -/
structure Line where
  label : String
  /-- The entries: one, or one per element of a list.  Shown one per line. -/
  entries : List String
  /-- Whether an entry's line breaks are its own (free text), and shown as line breaks.
  Otherwise a line break inside an entry is shown escaped, so that it cannot pass for the
  start of another entry. -/
  multiline : Bool := false
  /-- Whether an approver must not miss this line. -/
  warning : Bool := false
  deriving Inhabited, BEq, Repr

/-- Characters that would not be seen, or would change how what is around them is seen:
controls, bidirectional overrides and isolates, zero-width and other invisible characters,
spaces other than the ASCII one (which look like it and are not it), variation selectors
and tags.  The page shows each as its code point. -/
def hiddenChar (c : Char) : Bool :=
  let n := c.toNat
  n < 0x20 || (0x7f ≤ n && n ≤ 0x9f) ||
  n == 0xa0 || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200a) || n == 0x205f || n == 0x3000 ||
  n == 0xad || n == 0x34f || n == 0x61c || n == 0x115f || n == 0x1160 ||
  (0x17b4 ≤ n && n ≤ 0x17b5) || (0x180b ≤ n && n ≤ 0x180f) ||
  (0x200b ≤ n && n ≤ 0x200f) || (0x2028 ≤ n && n ≤ 0x202e) ||
  (0x2060 ≤ n && n ≤ 0x206f) || n == 0x3164 || (0xfe00 ≤ n && n ≤ 0xfe0f) ||
  n == 0xfeff || n == 0xffa0 || (0xfff0 ≤ n && n ≤ 0xfffb) ||
  (0x1d173 ≤ n && n ≤ 0x1d17a) || (0xe0000 ≤ n && n ≤ 0xe0fff)

/-- A character's code point, as `U+XXXX`. -/
def codePoint (c : Char) : String :=
  let hex := (String.ofList (Nat.toDigits 16 c.toNat)).toUpper
  "U+" ++ String.ofList (List.replicate (4 - min 4 hex.length) '0') ++ hex

/-- Pieces of text to show: as they are (`false`), or a hidden character to show by its code
point (`true`).  A line break is a piece as it is only when `multiline`; a tab always is. -/
def visiblePieces (s : String) (multiline : Bool) : List (Bool × String) :=
  let shown (c : Char) := c == '\t' || (multiline && c == '\n')
  let (acc, cur) := s.foldl (init := (([] : List (Bool × String)), "")) fun (acc, cur) c =>
    if hiddenChar c && !shown c then
      ((true, codePoint c) :: (if cur.isEmpty then acc else (false, cur) :: acc), "")
    else (acc, cur.push c)
  (if cur.isEmpty then acc else (false, cur) :: acc).reverse

/-- Whether a line has anything that is shown by its code point. -/
def Line.hasHidden (l : Line) : Bool :=
  l.entries.any fun e => (visiblePieces e l.multiline).any (·.1)

/-- Text for a terminal, hidden characters as `<U+XXXX>`. -/
def plainText (s : String) (multiline : Bool) : String :=
  String.join ((visiblePieces s multiline).map fun (h, t) => if h then s!"<{t}>" else t)

/-- A line's entries for a terminal. -/
def Line.plain (l : Line) : List String := l.entries.map (plainText · l.multiline)

/-- A JSON value, as an approver reads it: a string as itself (free text), an array of strings
one entry per element, anything else as JSON. -/
def readable (label : String) : Json → Line
  | .str s => { label, entries := [s], multiline := true }
  | .arr items =>
    if items.all (fun i => match i with | .str _ => true | _ => false) then
      { label, entries := items.filterMap Json.asString? }
    else { label, entries := [Json.render (.arr items)], multiline := true }
  | other => { label, entries := [Json.render other], multiline := true }

/-- The body, as an approver reads it: the fields of a JSON object one by one (a mail's `to`,
`cc`, `subject`, `text`, `attachments`), text as text, and anything that is not text flagged as
such, with its size, its hash and its first bytes in hexadecimal. -/
def bodyLines (body : Bytes) : List Line :=
  if body.size == 0 then []
  else match String.fromUTF8? body with
    | none =>
      let shown := min body.size 512
      let hex := Bytes.toHex (body.extract 0 shown)
      let rows := (List.range ((hex.length + 63) / 64)).map fun k =>
        ((hex.drop (k * 64)).take 64).toString
      [{ label := "body", warning := true
         entries := [s!"NOT TEXT: {body.size} bytes that are not UTF-8, so what they say is not shown",
                     s!"SHA-256 {Bytes.toHex (Sha256.hash body)}",
                     s!"the first {shown} bytes, in hexadecimal:"] ++ rows }]
    | some text =>
      match Json.parse text with
      | .ok (.obj fields) =>
        if Json.hasDuplicateKeys (.obj fields) then
          [{ label := "body", entries := [text], multiline := true }]
        else fields.map fun (k, v) => readable k v
      | _ => [{ label := "body", entries := [text], multiline := true }]

/-- The summary of a held request: what it is, where it goes, every header it carries but
those that only frame it, and what it says. -/
def Held.summary (h : Held) : List Line :=
  let r := h.request
  let one (label value : String) : Line := { label, entries := [value] }
  let query : List Line := if r.query.isEmpty then [] else
    [{ label := "query", entries := r.query.toList.map fun (k, v) => s!"{k}={v}" }]
  let headers := r.headers.toList.filter fun (k, v) =>
    let k := k.toLower
    !framingHeaders.contains k && !(k == "host" && v.toLower == r.authority.toLower)
  [one "method" r.method, one "scheme" r.scheme, one "host" r.authority, one "path" r.path]
    ++ query ++
    headers.map (fun (k, v) => one s!"header {k}" v) ++ bodyLines r.bodyPrefix

/-- A one-line description, for a log line or a notification. -/
def Held.oneLine (h : Held) : String :=
  s!"{h.request.method} {h.request.authority}{h.request.path} ({h.service}, grant {h.grant}, bearer {h.bearer})"

end Approval
end Kleis
