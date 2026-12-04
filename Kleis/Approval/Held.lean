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
   └──ttl passes───────────▶ expired
```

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
  token stands then: revoked or expired, it is not sent. -/
  token : String
  /-- The token's revocation ids; the first — the authority block's — is what tells whose
  request this is, for polling and withdrawing. -/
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
  deriving Inhabited

/-- The owner of a held request: its token's authority block. -/
def Held.owner (h : Held) : String := h.revocationIds.headD ""

/-- Whether a token is the one that made this request, or an attenuation of it. -/
def Held.ownedBy (h : Held) (revocationIds : List String) : Bool :=
  !h.owner.isEmpty && revocationIds.head? == some h.owner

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
        ("token", .str h.token), ("revocation_ids", .arr (h.revocationIds.map Json.str)),
        ("bearer", .str h.bearer), ("client_ip", .str h.clientIp),
        ("request", requestToJson h.request), ("digest", .str h.digest),
        ("decided_by", strOpt h.decidedBy), ("decided_key", strOpt h.decidedKey),
        ("decided_at", numOpt h.decidedAt),
        ("result", match h.result with | some r => r.toJson | none => .null)]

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
           | _ => none }

/-- What the bearer is told when polling: where it stands and, once sent, what came back —
never the token, nor the request it already has. -/
def Held.statusJson (h : Held) (pollUrl pageUrl : String) : Json :=
  .obj [("id", .str h.id), ("status", .str h.status.name),
        ("created", .num (toString h.created)), ("expires", .num (toString h.expires)),
        ("method", .str h.request.method), ("url", .str h.request.url),
        ("digest", .str h.digest), ("grant", .str h.grant),
        ("decided_by", strOpt h.decidedBy), ("decided_at", numOpt h.decidedAt),
        ("poll", .str pollUrl), ("approval_page", .str pageUrl),
        ("result", match h.result with | some r => r.toJson | none => .null)]

/-! ## What the approver reads

A summary is rendered from the stored request and nothing else — not from anything the bearer
says about it — so what the approver reads is what the tap approves. -/

/-- Headers not worth an approver's attention: framing, and what kleis replaces anyway. -/
def boringHeaders : List String :=
  ["host", "content-length", "transfer-encoding", "connection", "accept-encoding",
   "user-agent", "accept", "proxy-authorization", "authorization", "x-kleis-token",
   "expect", "keep-alive", "te"]

/-- One line of a summary: a label and its text. -/
abbrev Line := String × String

/-- A JSON value, as an approver reads it: a string as itself, an array of strings one per
line, anything else as JSON. -/
def readable : Json → String
  | .str s => s
  | .arr items =>
    if items.all (fun i => match i with | .str _ => true | _ => false) then
      "\n".intercalate (items.filterMap Json.asString?)
    else Json.render (.arr items)
  | other => Json.render other

/-- The body, as an approver reads it: the fields of a JSON object one by one (a mail's `to`,
`cc`, `subject`, `text`, `attachments`), text as text, and anything else by its size and hash. -/
def bodyLines (body : Bytes) : List Line :=
  if body.size == 0 then []
  else match String.fromUTF8? body with
    | none => [("body", s!"{body.size} bytes of binary data, SHA-256 {Bytes.toHex (Sha256.hash body)}")]
    | some text =>
      match Json.parse text with
      | .ok (.obj fields) =>
        if Json.hasDuplicateKeys (.obj fields) then [("body", text)]
        else fields.map fun (k, v) => (k, readable v)
      | _ => [("body", text)]

/-- The summary of a held request: what it is, where it goes, and what it says. -/
def Held.summary (h : Held) : List Line :=
  let r := h.request
  let query := if r.query.isEmpty then [] else
    [("query", "\n".intercalate (r.query.toList.map fun (k, v) => s!"{k}={v}"))]
  let headers := r.headers.toList.filter fun (k, _) => !boringHeaders.contains k
  [("method", r.method), ("host", r.authority), ("path", r.path)] ++ query ++
    headers.map (fun (k, v) => (s!"header {k}", v)) ++ bodyLines r.bodyPrefix

/-- A one-line description, for a log line or a notification. -/
def Held.oneLine (h : Held) : String :=
  s!"{h.request.method} {h.request.authority}{h.request.path} ({h.service}, grant {h.grant}, bearer {h.bearer})"

end Approval
end Kleis
