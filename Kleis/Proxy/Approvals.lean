import Kleis.Proxy.Forward
import Kleis.Proxy.ApprovalPage

/-!
# Approving a held request

A request an `approve` policy matched is held (`Proxy.hold`) and waits here for a person.
Three parties talk to this module:

```
the bearer, with its token
  GET    /.kleis/v1/approvals          its own held requests
  GET    /.kleis/v1/approvals/<id>     where one stands, and the origin's answer once sent
  DELETE /.kleis/v1/approvals/<id>     withdraw one still pending

the approver, in a browser, with a security key
  GET    /.kleis/approve/<id>          the page: what the request is, and two buttons
  POST   /.kleis/approve/<id>          a WebAuthn assertion: approve or deny
                                       (either with `?return=<url>`: where to go back to)

the operator, once per key
  GET    /.kleis/enrol                 the registration page (the code is in the fragment)
  POST   /.kleis/enrol                 a WebAuthn registration, with the code
```

The approver's side presents no token.  The page is reached by the approval id, which is
sixteen random bytes and is only ever told to the bearer that made the request and to whoever
the notification goes to; a tap is what decides, and a tap needs a registered key.

## What an approval does

1. The assertion is verified against the registered keys, over the challenge for this id, this
   action and the digest of the stored request (`Approval.confirm`).
2. The record moves from `pending` to `approved` under the approval lock — or does not, if
   something else moved it first, and nothing more happens.
3. The stored request is decided again, from scratch, as the token stands now — or, if that
   token was revoked or expired since and the request is bound to its identity, as the
   identity's current token would decide it: no valid token of the identity, the token revoked
   as compromised, or a grant changed since to refuse it, and it is not sent.  The decision
   must be `approve` (or `allow`), and `PendingRequest.release` checks that the request it is
   about has the digest the tap signed; either way it must be by the grant, and spend the
   credential, the record shows (`AuthorizedRequest.agrees`).
4. The credential is attached, the request sent once on a fresh connection, and the answer kept,
   up to `approvals.max_result`, for the bearer to poll.

Every step is in the audit log, with the approval id and who decided.
-/

namespace Kleis
namespace Proxy

open LeanBiscuit
open LeanBiscuit.Token (Biscuit)

/-- The relying party approvals are verified as. -/
def relyingParty (ctx : Context) : WebAuthn.RelyingParty :=
  { id := ctx.config.approvalRpId, origins := [ctx.config.approvalOrigin]
    requireUserVerification := ctx.config.approvals.requireUserVerification }

/-- Decode a whole body as `readBodyPrefix` would have decoded its prefix: the decoder sees at
most `cap` bytes, and is told the body is complete only if those are all of it. -/
def decodeWhole (decoder : Wire.Decoder) (entity : Bytes) (cap : Nat) :
    IO (Option Datalog.Value) := do
  if entity.size == 0 then return none
  let complete := entity.size ≤ cap
  let prefix_ := Bytes.take entity cap
  match decoder with
  | .pure d =>
    match d.step prefix_ complete with
    | .done v _ => return some v
    | _ => return none
  | .exec command args => if complete then Wire.runExec command args entity else return none
  | .opaque => return none

/-- What deciding a held request again came to. -/
structure Redecided where
  manifest : Service.Manifest
  choice : Policy.Choice
  decoded : Option Datalog.Value

/-- Decide a stored request again, exactly as `forward` decides one arriving: the same
manifest, the token's grants as they are now, the revocations in force now (`revoked`), the
facts remembered under `memoryKey`, and the time now. -/
def redecide (ctx : Context) (h : Approval.Held) (token : Biscuit) (now : Nat)
    (revoked : List String) (memoryKey : String) : IO (Except String Redecided) := do
  let registry ← ctx.registry.get
  let request := h.request
  let some manifest := registry.forHost? request.host
    | return .error (Policy.Rejection.unknownHost request.host).toString
  match Policy.candidates registry token manifest request.host with
  | .error r => return .error r.toString
  | .ok grants =>
    let decoder := manifest.decoderOfHeaders request.headers request
    let cap := min manifest.maxDecodePrefix ctx.config.maxDecodePrefix
    let decoded ← decodeWhole decoder request.bodyPrefix cap
    let remembered ← ctx.memory.factsForKey memoryKey
    let choice := Policy.choose grants fun grant => {
      request
      body := Policy.Body.classify decoder.configured (request.bodyPrefix.size != 0) decoded
      manifest, grant, token, revoked
      now, clientIp := h.clientIp, requestId := h.requestId, remembered }
    return .ok { manifest, choice, decoded }

/-- Read a whole response, keeping at most `max` bytes of its body. -/
partial def readWholeResponse (ctx : Context) (origin : Net.Stream) (method : String)
    (max : Nat) : IO Approval.Result := do
  let rec readHead (buf : Bytes) (searched : Nat) : IO (Http.Response × Bytes) := do
    match Http.readResponse buf method { maxHeadSize := ctx.config.maxHeadSize }
        (Http.resumeHeadSearch searched) with
    | .done r consumed =>
      if 100 ≤ r.status && r.status < 200 then readHead (Bytes.drop buf consumed) 0
      else pure (r, Bytes.drop buf consumed)
    | .error e => throw (IO.userError s!"the origin sent a malformed response: {e}")
    | .need =>
      let chunk ← origin.read 65536
      if chunk.size == 0 then throw (IO.userError "the origin closed before answering")
      readHead (buf ++ chunk) buf.size
  let (response, received) ← readHead ByteArray.empty 0
  let headers := response.headers.filter fun (k, _) =>
    !["connection", "keep-alive", "transfer-encoding", "content-length"].contains k
  let result : Approval.Result := { status := some response.status, headers := headers }
  -- Collect the body, keeping at most `max` bytes of it.
  let keep (acc chunk : Bytes) : Bytes × Bool :=
    if acc.size + chunk.size ≤ max then (acc ++ chunk, false)
    else (acc ++ Bytes.take chunk (max - min max acc.size), true)
  match response.framing with
  | .empty => return result
  | .length n =>
    let rec goLength (acc : Bytes) (seen : Nat) (truncated : Bool) : IO Approval.Result := do
      if seen ≥ n then return { result with body := acc, truncated }
      let chunk ← origin.read (min 65536 (n - seen))
      if chunk.size == 0 then
        return { result with body := acc, truncated, error := some "the origin closed mid-body" }
      let (acc, t) := keep acc chunk
      goLength acc (seen + chunk.size) (truncated || t)
    let first := Bytes.take received n
    let (acc, t) := keep ByteArray.empty first
    goLength acc first.size t
  | .chunked =>
    let rec goChunked (r : Http.Chunked.Reader) (pending : Bytes) : IO Approval.Result := do
      let fed ← match r.feed pending with
        | .ok v => pure v
        | .error e => throw (IO.userError s!"the origin's chunked body is malformed: {e}")
      match fed with
      | (r, some _) => return { result with body := r.entity, truncated := r.overflow }
      | (r, none) =>
        let chunk ← origin.read 65536
        if chunk.size == 0 then
          return { result with body := r.entity, truncated := r.overflow
                               error := some "the origin closed mid-body" }
        goChunked r chunk
    goChunked { limit := max } received
  | .untilClose =>
    let rec goClose (acc : Bytes) (truncated : Bool) : IO Approval.Result := do
      let chunk ← origin.read 65536
      if chunk.size == 0 then return { result with body := acc, truncated }
      let (acc, t) := keep acc chunk
      goClose acc (truncated || t)
    let (acc, t) := keep ByteArray.empty received
    goClose acc t

/-- Send a request whose whole body is in hand, on a fresh connection, and read the answer. -/
def sendStored (ctx : Context) (outgoing : Model.Request) : IO Approval.Result := do
  let body := outgoing.bodyPrefix
  let headers := (Http.stripFixedHopByHop outgoing.headers)
    |> (Http.Headers.remove · "expect")
    |> (Http.Headers.set · "host" outgoing.authority)
    |> (framedAs · (if body.size == 0 then .empty else .length body.size)
          (body.size != 0 || outgoing.method == "POST" || outgoing.method == "PUT"))
    |> (Http.Headers.set · "connection" "close")
  let head ← match Http.writeRequest {
      method := outgoing.method, target := outgoing.originTarget, version := "HTTP/1.1"
      headers, framing := if body.size == 0 then .empty else .length body.size } with
    | .ok head => pure head
    | .error e => throw (IO.userError s!"the request to `{outgoing.host}` cannot be written: {e}")
  let origin ← Net.openOrigin ctx.clientCtx outgoing.scheme outgoing.host
    (UInt16.ofNat outgoing.port) (idleSeconds := ctx.config.idleTimeoutSeconds)
    (closeGraceSeconds := ctx.config.closeGraceSeconds)
  try
    origin.write head
    if body.size > 0 then origin.write body
    readWholeResponse ctx origin outgoing.method ctx.config.approvals.maxResult
  finally
    origin.close

/-- Write a record's final state, and audit it. -/
private def finish (ctx : Context) (h : Approval.Held) (status : Approval.Status)
    (result : Approval.Result) (event outcome : String)
    (credential : Option (String × String) := none) : IO Approval.Held := do
  let now ← Store.now
  let updated ← Approval.transition h.id fun h' =>
    if h'.status != .approved then .error "the record moved on while it was being sent"
    else .ok { h' with status, result := some result }
  if ctx.config.audit then
    ctx.audit.append (approvalAudit h now event outcome (status := result.status)
      (credential := credential) (who := match h.decidedBy, h.decidedKey with
        | some n, some k => some (n, k)
        | _, _ => none))
  match updated with
  | some (.ok h') => return h'
  | _ => return { h with status, result := some result }

/-- The revocation list as it is on disk now, merged into the daemon's copy; a list that cannot
be read is an error, not an empty list. -/
def reloadRevocations (ctx : Context) : IO (Except String Token.Revocations) := do
  try
    ctx.revocations.modify (← Token.loadRevocations).merge
    return .ok (← ctx.revocations.get)
  catch e => return .error s!"the revocation list could not be read: {e}"

/-- Why an approved request must not be sent after all, read from the revocation list as it is
now: its token was revoked as compromised, or (`revoked` and `decidedAt` being what it was decided
against) is dead since, or the identity it is decided as has no valid token left.  A list that
cannot be read is a reason too. -/
def lastCheck (ctx : Context) (h : Approval.Held) (revoked : List String) (decidedAt : Nat) :
    IO (Option String) := do
  match ← reloadRevocations ctx with
  | .error e => return some e
  | .ok last =>
    if let some why := h.meta.compromisedWhy? last.compromised then return some why
    let later ← Store.now
    match h.meta.ownTokenDead? revoked decidedAt, h.identity with
    | none, _ => return h.meta.ownTokenDead? last.ids later last.compromised
    | some why, some identity =>
      return if (← Token.liveRecordOf? identity last.ids later).isNone
        then some (Approval.identityGone why) else none
    | some why, none => return some why

/-- Send an approved request: decide it again, release it on the tap, attach the credential,
send it, keep the answer.  `h` is the record as `approved` left it. -/
def execute (ctx : Context) (h : Approval.Held) (confirmed : Approval.Confirmed) :
    IO Approval.Held := do
  let now ← Store.now
  let failWith (e : String) : IO Approval.Held :=
    finish ctx h .failed { error := some e } "failed" s!"approved, and not sent: {e}"
  let token ← match Token.parse h.token ctx.rootPublic with
    | .ok t => pure t
    | .error e => return ← failWith s!"the token no longer verifies: {e}"
  -- Read from disk now, not taken from the daemon's copy, which a revocation made with the command
  -- line reaches only at the next reload: one made since the request was approved still stops it.
  -- A list that cannot be read is not taken for an empty one: nothing is sent.
  let revocations ← match ← reloadRevocations ctx with
    | .ok r => pure r
    | .error e => return ← failWith e
  let revoked := revocations.ids
  -- Revoked as compromised — the token, or the one it was attenuated from — and it is not sent,
  -- whichever token of its identity is valid: whoever holds it is not known to be whoever the
  -- identity stands for.
  if let some why := h.meta.compromisedWhy? revocations.compromised then
    return ← failWith why
  -- Who the request is decided again as.  While the token that held it is valid, that token.
  -- Once it is revoked or expired, a request bound to its identity is decided as the identity's
  -- current token would decide it: the same authority block — facts, grants, rules, checks —
  -- less the old token's expiry, against the revocations in force now less the old token's own
  -- (the one this is in place of: a valid token of the identity was found against them all),
  -- and with what that token remembered.  A token of another identity never speaks for it: the
  -- identity is the digest of exactly that authority block.  No valid token of the identity,
  -- and it is not sent.
  let (speaker, revokedNow, memoryKey) ←
    match h.meta.ownTokenDead? revoked now, h.identity with
    | some why, some identity =>
      if Token.ownIdentity? token != some identity then
        return ← failWith "the stored token is not of the identity the request is bound to"
      match ← Token.liveRecordOf? identity revoked now with
      | none => return ← failWith (Approval.identityGone why)
      | some current =>
        let own := (Biscuit.revocationIdentifiers token).map Bytes.toHex
        pure (Token.withoutExpiry token, revoked.filter (!own.contains ·),
          current.revocationIds.headD "")
    | _, _ => pure (token, revoked, Memory.keyOf token)
  match ← redecide ctx h speaker now revokedNow memoryKey with
  | .error e => failWith e
  | .ok { manifest, choice, decoded } =>
    -- The decision must still be to hold the request (or, if the grant has since been changed
    -- to allow it outright, to allow it); and a held decision is released only on a tap over
    -- the very bytes it is about.
    -- Either way, under the grant and on the credential the approver was shown.
    let authorized ← match choice.outcome.pending, choice.outcome.authorized with
      | some p, _ => match p.release confirmed h.grant h.credential with
        | .ok a => pure a
        | .error e => return ← failWith e
      | none, some a => match a.agrees h.grant h.credential with
        | .ok () => pure a
        | .error e => return ← failWith e
      | none, none => return ← failWith s!"decided again, it is refused: {choice.reason}"
    let (outgoing, spent) ← try attachCredential ctx manifest choice.grant h.request authorized
      catch e => return ← failWith s!"the credential could not be obtained: {e}"
    -- Deciding again and getting the credential can take seconds: what was revoked meanwhile
    -- still stops the request, just before it is sent.
    if let some why ← lastCheck ctx h revoked now then return ← failWith why
    let result ← try sendStored ctx outgoing
      catch e => pure { error := some s!"the origin could not be reached: {e}" }
    if let some s := result.status then
      if 200 ≤ s && s < 300 then
        let facts := manifest.remember h.request decoded
        if !facts.isEmpty then ctx.memory.addForKey memoryKey facts
    let status := if result.status.isSome then Approval.Status.executed else .failed
    finish ctx h status result (if status == .executed then "executed" else "failed")
      s!"sent after approval: {choice.reason}" spent

/-! ## The bearer's side -/

/-- A record as it stands now: a pending one whose time has passed is marked expired, and one
that can never be sent — its token revoked or past its own expiry, and no other token of its
identity valid — is withdrawn (`voidIfDead`), each audited, on the first look after it
happened. -/
def current (ctx : Context) (id : String) : IO (Option Approval.Held) := do
  let now ← Store.now
  match ← Approval.expireIfDue id now with
  | none => return none
  | some (h, justExpired) =>
    if justExpired && ctx.config.audit then
      ctx.audit.append (approvalAudit h now "expired" "nobody decided before it expired")
    if h.status != .pending then return some h
    return (← voidIfDead ctx id now).getD h

/-- Answer with JSON. -/
private def json (client : Net.Stream) (status : Nat) (body : Json) : IO Unit :=
  client.write (Http.simpleResponse status "application/json" (Json.render body ++ "\n"))

/-- Who a token is, asking about held requests (`Approval.Caller`): its revocation ids, and its
identity if it is unattenuated. -/
def callerOf (token : Biscuit) : Approval.Caller :=
  { revocationIds := (Biscuit.revocationIdentifiers token).map Bytes.toHex
    identity := Token.ownIdentity? token }

/-- `GET` and `DELETE` under `/.kleis/v1/approvals`, for the bearer: only its own requests —
those held for this token or for one it was attenuated from, and, for an unattenuated token,
those any unattenuated token of the same identity made, such as the one it replaced
(`Held.ownedBy`).  What the origin sent back is shown only to the token that made the request
or an attenuation of it (`Caller.holdsDirectly`); one of the same identity is told where it
stands, not the headers and body. -/
def handleApprovalApi (ctx : Context) (client : Net.Stream) (method path : String)
    (token : Biscuit) : IO Unit := do
  let mine := callerOf token
  let rest := Str.stripPrefix path "/.kleis/v1/approvals"
  let id := Str.stripPrefix rest "/"
  if rest.isEmpty || rest == "/" then
    if method != "GET" then return ← json client 405 (.obj [("error", .str "GET only")])
    let mut out : Array Json := #[]
    for m in ← Approval.listMeta do
      if mine.sees m.revocationIds m.identity then
        if let some h ← current ctx m.id then
          out := out.push (h.statusJson (approvalPoll ctx h.id) (approvalPage ctx h.id)
            (mine.holdsDirectly h.revocationIds))
    return ← json client 200 (.obj [("approvals", .arr out.toList)])
  let some h ← current ctx id
    | return ← json client 404 (.obj [("error", .str "no such approval")])
  if !h.ownedBy mine then
    return ← json client 404 (.obj [("error", .str "no such approval")])
  let withResult := mine.holdsDirectly h.revocationIds
  match method with
  | "GET" => json client 200 (h.statusJson (approvalPoll ctx h.id) (approvalPage ctx h.id) withResult)
  | "DELETE" =>
    match ← Approval.transition id (fun h =>
        if h.status == .pending then .ok { h with status := .withdrawn }
        else .error s!"it is {h.status.name}, not pending") with
    | some (.ok h) =>
      if ctx.config.audit then
        ctx.audit.append (approvalAudit h (← Store.now) "withdrawn" "withdrawn by the bearer")
      json client 200 (h.statusJson (approvalPoll ctx h.id) (approvalPage ctx h.id) withResult)
    | some (.error e) => json client 409 (.obj [("error", .str e)])
    | none => json client 404 (.obj [("error", .str "no such approval")])
  | _ => json client 405 (.obj [("error", .str "GET or DELETE")])

/-! ## The approver's side -/

/-- Headers every page and answer of the approver's side carries: no framing by anyone (a page
whose buttons could be overlaid is a page whose tap could be stolen), no caching, no sniffing,
and scripts only by nonce. -/
def pageHeaders (nonce : String) : Http.Headers :=
  #[("content-security-policy",
     s!"default-src 'none'; script-src 'nonce-{nonce}'; style-src 'unsafe-inline'; \
       connect-src 'self'; img-src 'self'; frame-ancestors 'none'; base-uri 'none'; \
       form-action 'none'"),
    ("x-frame-options", "DENY"), ("cache-control", "no-store"),
    ("x-content-type-options", "nosniff"), ("referrer-policy", "no-referrer")]

/-- Answer the page's script with JSON. -/
private def pageJson (client : Net.Stream) (status : Nat) (body : Json) : IO Unit :=
  client.write (Http.simpleResponse status "application/json" (Json.render body ++ "\n")
    (pageHeaders "none"))

/-- Read a small body in full. -/
private def readJsonBody (client : Net.Stream) (wire : Http.Request) (already : Bytes) :
    IO (Except String Json) := do
  match wire.framing with
  | .length n =>
    if n > 65536 then return .error "the body is too large"
    let rest ← client.readExactly (n - min n already.size)
    let body := Bytes.take (already ++ rest) n
    if body.size < n then return .error "the client closed mid-body"
    return (Json.parse (Bytes.toStringLossy body)).mapError (s!"the body is not JSON: {·}")
  | _ => return .error "send the body with a Content-Length"

/-- A base64url field of the page's post. -/
private def b64Field (j : Json) (k : String) : Except String Bytes :=
  match j.str? k >>= Base64.decodeUrl? with
  | some b => .ok b
  | none => .error s!"`{k}` is missing or not base64url"

/-- How many refused taps are audited in a minute, at most.  The approval page takes no token,
so whoever has a link can post refused taps as fast as they like; past this many, they are
counted, and the count is audited with the next one logged. -/
def refusedTapsPerMinute : Nat := 20

/-- The refused taps of the current minute: when it began, how many were audited, and how many
were not. -/
initialize refusedTaps : IO.Ref (Nat × Nat × Nat) ← IO.mkRef (0, 0, 0)

/-- Whether to audit a refused tap now, and how many went unaudited before it. -/
def admitRefusedTap (now : Nat) : IO (Option Nat) :=
  refusedTaps.modifyGet fun (start, logged, dropped) =>
    let (start, logged) := if now ≥ start + 60 then (now, 0) else (start, logged)
    if logged < refusedTapsPerMinute then (some dropped, (start, logged + 1, 0))
    else (none, (start, logged, dropped + 1))

/-- `POST /.kleis/approve/<id>`: a tap, verified, and acted on. -/
def decide (ctx : Context) (id : String) (body : Json) (clientIp : String) :
    IO (Nat × Json) := do
  let some action := (body.str? "action") >>= Approval.Action.ofName?
    | return (400, .obj [("error", .str "`action` is `approve` or `deny`")])
  let assertion : Except String WebAuthn.AssertionResponse := do
    pure { credentialId := ← b64Field body "credential_id"
           clientDataJSON := ← b64Field body "client_data"
           authenticatorData := ← b64Field body "authenticator_data"
           signature := ← b64Field body "signature"
           userHandle := (body.str? "user_handle") >>= Base64.decodeUrl? }
  let assertion ← match assertion with
    | .ok a => pure a
    | .error e => return (400, .obj [("error", .str e)])
  let some h ← current ctx id | return (404, .obj [("error", .str "no such approval")])
  if h.status != .pending then
    let why := match h.status, h.result.bind (·.error) with
      | .withdrawn, some e => s!": {e}"
      | _, _ => ""
    return (409, .obj [("error", .str s!"this request is {h.status.name}, not pending{why}"),
                       ("status", .str h.status.name)])
  let some requestDigest := Bytes.ofHex? h.digest
    | return (500, .obj [("error", .str "the stored digest does not read")])
  -- The stored request's digest is computed again rather than trusted from the record: what
  -- the tap is checked against is what will be sent.
  if Approval.digest h.request != requestDigest then
    return (500, .obj [("error", .str "the stored request does not match its digest")])
  let approvers ← Approval.loadApprovers
  let now ← Store.now
  match Approval.confirm (relyingParty ctx) approvers id action requestDigest assertion with
  | .error e =>
    if ctx.config.audit then
      if let some dropped ← admitRefusedTap now then
        let more := if dropped == 0 then "" else
          s!" ({dropped} more refused taps were not logged before this one)"
        ctx.audit.append { approvalAudit h now "refused-tap" s!"a tap was refused: {e}{more}" with
          clientIp }
    return (403, .obj [("error", .str e)])
  | .ok (confirmed, approver) =>
    Approval.updateApprover approver
    let who := (confirmed.approver, Bytes.toHex confirmed.credentialId)
    let next := if action == .approve then Approval.Status.approved else .denied
    match ← Approval.transition id (fun h =>
        if h.status != .pending then .error s!"this request is {h.status.name}, not pending"
        else if h.expiredAt now then .error "this request has expired"
        else .ok { h with status := next, decidedBy := some who.1, decidedKey := some who.2
                          decidedAt := some now }) with
    | none => return (404, .obj [("error", .str "no such approval")])
    | some (.error e) => return (409, .obj [("error", .str e)])
    | some (.ok h) =>
      if ctx.config.audit then
        let event := if action == .approve then "approved" else "denied"
        ctx.audit.append (approvalAudit h now event s!"{event} by {who.1}" (who := some who))
      if action == .deny then
        return (200, .obj [("status", .str h.status.name)])
      let h ← execute ctx h confirmed
      return (200, .obj [("status", .str h.status.name),
                         ("result", match h.result with
                           | some r => r.toJson (full := false)
                           | none => .null)])

/-- `POST /.kleis/enrol`: register a key with a one-time code. -/
def enrol (ctx : Context) (body : Json) (clientIp : String) : IO (Nat × Json) := do
  let some code := body.str? "code" | return (400, .obj [("error", .str "`code` is missing")])
  let fields : Except String WebAuthn.RegistrationResponse := do
    pure { clientDataJSON := ← b64Field body "client_data"
           attestationObject := ← b64Field body "attestation_object"
           transports := (body.arr? "transports").filterMap Json.asString? }
  let response ← match fields with
    | .ok r => pure r
    | .error e => return (400, .obj [("error", .str e)])
  match ← Approval.peekEnrolment code with
  | .error e => return (403, .obj [("error", .str e)])
  | .ok _ =>
  match WebAuthn.verifyRegistration (relyingParty ctx) (Approval.enrolChallenge code)
      [.es256, .edDsa] response with
  | .error e => return (403, .obj [("error", .str s!"the registration was refused: {reprStr e}")])
  | .ok cred =>
    -- A key whose credential may be synced to other devices is a passkey in somebody's
    -- cloud account, not a key in the approver's pocket.
    if cred.backupEligible && !ctx.config.approvals.allowSyncedKeys then
      return (403, .obj [("error", .str "this credential can be synced to other devices (a \
        passkey), and only a hardware security key may approve; set \
        `approvals.allow_synced_keys` to allow it")])
    -- Consumed only now, by a registration that verified, and only once.
    match ← Approval.takeEnrolment code with
    | .error e => return (403, .obj [("error", .str e)])
    | .ok name =>
      let now ← Store.now
      let approver : Approval.Approver := {
        name, credentialId := cred.id, publicKey := cred.publicKey, signCount := cred.signCount
        backupEligible := cred.backupEligible, userHandle := enrolUserHandle, created := now }
      match ← Approval.addApprover approver with
      | .error e => return (409, .obj [("error", .str e)])
      | .ok () =>
        if ctx.config.audit then
          ctx.audit.append {
            time := now, requestId := ← ctx.nextRequestId, method := "POST"
            url := "/.kleis/enrol", clientIp, service := "kleis", manifestVersion := ""
            grant := "", grantVersion := "", revocationIds := [], allowed := true
            outcome := s!"key {approver.idHex} enrolled as approver `{name}`", facts := []
            credential := none, status := some 200
            approval := some (.obj [("event", .str "enrolled"), ("by", .str name),
                                    ("key", .str approver.idHex)]) }
        return (200, .obj [("enrolled", .str name), ("key", .str approver.idHex)])

/-- The answer to a post, naming where to go back to — the return URL with the outcome — when
the page was opened with an accepted one and the answer says where the record stands.  The URL
is taken again from the post's own target and checked again (`ReturnUrl.ofTarget?`), never from
its body. -/
def withReturn (returnTo : Option String) (id : String) (answer : Json) : Json :=
  match returnTo, answer, answer.str? "status" with
  | some url, .obj fields, some status =>
    .obj (fields ++ [("return_to", .str (ReturnUrl.withOutcome url id status))])
  | _, _, _ => answer

/-- The token that made a held request, for its page: the record it was issued with — filed
under its last revocation id for a task token made by `/.kleis/v1/derive`, else under the
first — and whether it still works. -/
def askingTokenOf (ctx : Context) (h : Approval.Held) (now : Nat) : IO AskingToken := do
  let revocations ← ctx.revocations.get
  let mut record : Option Token.IssuedRecord := none
  for id in (h.revocationIds.getLast?.toList ++ h.revocationIds.head?.toList).eraseDups do
    if record.isNone then
      record ← Token.recordFiledUnder? id
  return {
    id := match record with
      | some r => r.revocationIds.headD ""
      | none => h.revocationIds.getLast?.getD ""
    issued := record.map (·.issued)
    dead := h.meta.ownTokenDead? revocations.ids now revocations.compromised }

/-- Is this request for the approver's side? -/
def isApprovalUiTarget (target : String) : Bool :=
  let path := Str.pathOnly target
  path.startsWith "/.kleis/approve/" || path == "/.kleis/enrol"

/-- Serve the approver's side: the pages and what they post. -/
def handleApprovalUi (ctx : Context) (client : Net.Stream) (wire : Http.Request) (rest : Bytes)
    (clientIp : String) : IO Unit := do
  let path := Str.pathOnly wire.target
  let nonce ← Store.randomId 16
  let page (status : Nat) (html : String) : IO Unit :=
    client.write (Http.simpleResponse status "text/html; charset=utf-8" html (pageHeaders nonce))
  if path == "/.kleis/enrol" then
    match wire.method with
    | "GET" => page 200 (enrolPage ctx.config (← Approval.loadApprovers) nonce)
    | "POST" =>
      match ← readJsonBody client wire rest with
      | .error e => pageJson client 400 (.obj [("error", .str e)])
      | .ok body =>
        let (status, answer) ← enrol ctx body clientIp
        pageJson client status answer
    | _ => pageJson client 405 (.obj [("error", .str "GET or POST")])
  else
    let id := Str.stripPrefix path "/.kleis/approve/"
    let returnTo := ReturnUrl.ofTarget? ctx.config.approvals.returnOrigins wire.target
    match wire.method with
    | "GET" =>
      match ← current ctx id with
      | none => page 404 (notFoundPage nonce returnTo)
      | some h =>
        let approvers ← Approval.loadApprovers
        let asker ← askingTokenOf ctx h (← Store.now)
        page 200 (approvalPageHtml ctx.config h approvers nonce returnTo (some asker))
    | "POST" =>
      match ← readJsonBody client wire rest with
      | .error e => pageJson client 400 (.obj [("error", .str e)])
      | .ok body =>
        let (status, answer) ← decide ctx id body clientIp
        pageJson client status (withReturn returnTo id answer)
    | _ => pageJson client 405 (.obj [("error", .str "GET or POST")])

end Proxy
end Kleis
