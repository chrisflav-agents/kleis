import Kleis.Proxy.Context
import Kleis.Proxy.Body
import Kleis.Credential.Secret
import Kleis.Http.Writer
import Kleis.Net.Client
import Kleis.Policy.Select
import Kleis.Approval.Store
import LeanBiscuit.Util.Time

/-!
# One request, end to end

Read the body prefix, turn everything into facts, decide, attach the
credential, forward, relay the answer, write the audit record.

The order is not negotiable and the types say so: `Credential.bind` takes an
`AuthorizedRequest`, and the only thing that makes one is the authorizer.  So
the sequence below cannot be rearranged into one that spends a credential
first, however it is edited.

## What a refusal looks like

A refusal quotes the checks that failed and the request identifier.  A bearer
who cannot see *why* a push was refused will retry it, and then ask a human;
telling them `check all ref_update($ref), $ref.starts_with("refs/heads/dev/")`
failed answers the question without anybody being paged.  It gives away only
what the bearer's own grant already says.
-/

namespace Kleis
namespace Proxy

open LeanBiscuit
open LeanBiscuit.Token (Biscuit AuthorizerBuilder Authorizer)

/-- Write a refusal to the client.

Never throws: a client that has gone away cannot be told anything, and a refusal
that failed must not take the audit record written after it down with it — a
bearer could otherwise make credentialed requests and leave no trace simply by
closing the connection early. -/
def refuse (client : Net.Stream) (status : Nat) (requestId reason : String) : IO Unit := do
  let body := s!"kleis: {reason}\n\nrequest {requestId}\n"
  try
    client.write (Http.simpleResponse status "text/plain; charset=utf-8" body
      #[("x-kleis-request-id", requestId)])
  catch _ => pure ()

/-- Does the token still hold — unrevoked, unexpired, its own checks passing?

The same evaluation a proxied request gets, minus a grant: a token's checks are
the bearer's, and an expired issuer credential must stop working here exactly
as an expired bearer token stops working at the proxy. -/
def tokenHolds (ctx : Context) (token : Biscuit) : IO (Except String Unit) := do
  let revoked := (← ctx.revocations.get).ids
  let ids := (Biscuit.revocationIdentifiers token).map Bytes.toHex
  if ids.any revoked.contains then return .error "the token is revoked"
  let now ← Store.now
  let builder : AuthorizerBuilder := {
    facts := [⟨⟨"time", [.date now]⟩⟩]
    rules := [], checks := [], scopes := []
    policies := [{ queries := [{ head := ⟨"query", []⟩, body := [], expressions := []
                                 scopes := [] }], kind := .allow }]
    externs := Policy.standard, limits := {} }
  match Authorizer.build builder token with
  | .error e => return .error (TokenError.toString e)
  | .ok a =>
    match (Authorizer.authorizeWithState a).1 with
    | .ok _ => return .ok ()
    | .error e => return .error (TokenError.toString e)

/-- Everything needed to forward one request. -/
structure Job where
  /-- The client's stream. -/
  client : Net.Stream
  /-- The wire request. -/
  wire : Http.Request
  /-- Bytes read past the head, which are the start of the body. -/
  pipelined : Bytes
  /-- `http` or `https`, as the client sees it. -/
  scheme : String
  /-- The authority a `CONNECT` established, if any. -/
  tunnel : Option (String × Nat)
  /-- The bearer's verified token. -/
  token : Biscuit
  /-- The client's address. -/
  clientIp : String
  /-- Whether this is the last request the connection will carry, so the response
  says `Connection: close` rather than leaving the client to find out. -/
  closeAfter : Bool := false

/-- What relaying a response came to. -/
structure Relayed where
  /-- The origin's status. -/
  status : Nat
  /-- Whether the response ended where its framing said and nothing followed it,
  so that the connection it came on is in a known state and may carry another
  request. -/
  clean : Bool
  /-- Whether the origin asked to close its connection. -/
  originCloses : Bool

/-- Relay a response from the origin to the client, streaming the body.

`none` when the origin closed before sending a single byte, which is what an
idle connection the origin has already given up on looks like.

Interim responses (`100 Continue`, `103 Early Hints`) are read and dropped.
The request was already relayed whole, so a `100` tells the client nothing, and
relaying one *as* the response would end the exchange before the real answer
arrived — a push large enough for git to send `Expect: 100-continue` would hang.
A `101 Switching Protocols` is relayed and ends the connection: the proxy
forwards no `Upgrade`, so an origin sending one is not one to keep talking to.

Nothing past the end of the response is relayed.  An origin that sent more than
one response's worth has a connection in a state nobody can account for, so it
is not pooled. -/
private def relayResponse (ctx : Context) (origin client : Net.Stream) (method : String)
    (requestId : String) (closeClient : Bool) (started : IO.Ref Bool) :
    IO (Option Relayed) := do
  let first ← origin.read 65536
  if first.size == 0 then return none
  -- `searched` bytes of `buf` hold no end of the head, so each read is searched once.
  let rec readHead (buf : Bytes) (searched fuel : Nat) : IO (Http.Response × Bytes) := do
    match fuel with
    | 0 => throw (IO.userError "the origin's response head never ended")
    | fuel + 1 =>
      match Http.readResponse buf method { maxHeadSize := ctx.config.maxHeadSize }
          (Http.resumeHeadSearch searched) with
      | .done r consumed =>
        if 100 ≤ r.status && r.status < 200 && r.status != 101 then
          readHead (Bytes.drop buf consumed) 0 fuel
        else pure (r, Bytes.drop buf consumed)
      | .error e => throw (IO.userError s!"the origin sent a malformed response: {e}")
      | .need => do
        let chunk ← origin.read 65536
        if chunk.size == 0 then throw (IO.userError "the origin closed mid-response")
        readHead (buf ++ chunk) buf.size fuel
  let (response, received) ← readHead first 0 4096
  let switching := response.status == 101
  let delimited := response.framing != .untilClose && !switching
  let originCloses := (Http.Headers.tokens response.headers "connection").contains "close"
    || response.version == "HTTP/1.0" || switching
  -- The hop-by-hop fields belong to the connection with the origin, not to the
  -- one with the client, and the request identifier is added so that a bearer
  -- can quote it.
  let headers := (Http.stripHopByHop response.headers)
    |> (Http.Headers.set · "x-kleis-request-id" requestId)
  -- The framing kleis relays the body by, written again: a response's `Connection`
  -- cannot name it away (`Http.readResponse` refuses one that tries), and the length
  -- here is the one the relay keeps to.  A body-less response keeps the origin's
  -- `Content-Length`, which for `HEAD` or `304` describes a body not sent.
  let headers := match response.framing with
    | .chunked => Http.Headers.set (Http.Headers.remove headers "content-length")
        "transfer-encoding" "chunked"
    | .length n => Http.Headers.set headers "content-length" (toString n)
    | _ => headers
  -- A body that ends only when the connection does cannot be followed by
  -- another response on it, and the client has to be told.
  let headers := if closeClient || !delimited then Http.Headers.set headers "connection" "close"
    else headers
  let (body, excess) := splitAtFraming response.framing received
  if let some e := Http.headersError? headers then
    throw (IO.userError s!"the response cannot be written: {e}")
  started.set true
  client.write (Http.writeResponse { response with headers })
  client.write body
  let sent : BodyPrefix :=
    { raw := body, entity := body
      complete := false
      framingDone := match response.framing with
        | .empty => true
        | .length n => body.size ≥ n
        | .chunked => match Http.Chunked.scan body with
          | .done _ => true
          | _ => false
        | .untilClose => false }
  let after ← relayBody origin client response.framing sent
  return some { status := response.status
                clean := delimited && excess.size == 0 && after.size == 0
                originCloses }

/-- A request's head with the framing kleis decided on and relays, whatever the client
wrote: `Content-Length: n` for `n` bytes, `Transfer-Encoding: chunked` for a body
kleis frames again, and neither for no body — but `Content-Length: 0` where the
client sent one, since some origins want a length on every `POST`.  The head an
origin reads and the bytes it is sent cannot then disagree about where the body
ends. -/
def framedAs (h : Http.Headers) (framing : Http.Framing) (hadLength : Bool) : Http.Headers :=
  let h := Http.Headers.removeAll h ["content-length", "transfer-encoding"]
  match framing with
  | .length n => Http.Headers.set h "content-length" (toString n)
  | .chunked => Http.Headers.set h "transfer-encoding" "chunked"
  | .empty => if hadLength then Http.Headers.set h "content-length" "0" else h
  | .untilClose => h

/-- Send a request on an origin connection, returning `false` if the
connection turned out to be dead before anything was written. -/
private def sendHead (origin : Net.Stream) (head : Bytes) (body : BodyPrefix) : IO Bool := do
  try
    origin.write head
    origin.write body.raw
    return true
  catch _ => return false

/-- Methods that may be sent a second time if the first attempt is in doubt. -/
private def idempotent (method : String) : Bool :=
  method == "GET" || method == "HEAD" || method == "OPTIONS"

/-- Send the request upstream and relay the answer.  Returns the status and
whether the client's connection may carry another request.

A connection to the same origin left idle by an earlier request is reused when
there is one, which matters for git: a clone is a handful of requests, and each
one paying for a new TLS handshake with the origin is most of what it costs.  A
reused connection may have been closed by the origin in the meantime, so only a
request that is safe to send twice goes on one — a `GET`, `HEAD` or `OPTIONS`
whose whole body is in hand — and is sent again on a fresh connection if the old
one closes before answering.  Everything else gets a fresh connection: a `POST`
the origin acted on before dropping the connection must not be acted on twice.

`started` is set once any of the response has been written to the client, so a
caller handling a failure knows whether an error response can still be sent. -/
private def sendUpstream (ctx : Context) (job : Job) (outgoing : Model.Request)
    (body : BodyPrefix) (requestId : String) (started : IO.Ref Bool)
    (allow : Option (Std.Net.SocketAddress → Bool) := none) :
    IO (Option Nat × Bool) := do
  let key := s!"{outgoing.scheme}://{outgoing.host}:{outgoing.port}"
  -- A connection checked against `allow` is not put in the pool, where a request
  -- that was not checked could pick it up.
  let pooling := ctx.config.upstreamIdleSeconds > 0 && allow.isNone
  let clientCloses := (Http.Headers.tokens job.wire.headers "connection").contains "close"
    || job.wire.version == "HTTP/1.0" || job.closeAfter
  -- `Expect` is dropped as well as the hop-by-hop fields: the proxy already
  -- holds the start of the body and relays the rest unasked, so an origin's
  -- `100 Continue` would only be one more response to throw away.
  -- The fixed hop-by-hop fields only: what the client's `Connection` named went when
  -- the request was read, so that nothing kleis has added since can be named away.
  let headers := (Http.stripFixedHopByHop outgoing.headers)
    |> (Http.Headers.remove · "expect")
    |> (Http.Headers.set · "host" outgoing.authority)
    |> (framedAs · job.wire.framing (Http.Headers.contains job.wire.headers "content-length"))
    |> (fun h => if pooling then h else Http.Headers.set h "connection" "close")
  let head ← match Http.writeRequest {
      method := outgoing.method, target := outgoing.originTarget
      version := "HTTP/1.1", headers, framing := job.wire.framing } with
    | .ok head => pure head
    | .error e => throw (IO.userError s!"the request to `{outgoing.host}` cannot be written: {e}")
  let openFresh : IO Net.Stream :=
    Net.openOrigin ctx.clientCtx outgoing.scheme outgoing.host (UInt16.ofNat outgoing.port) allow
      ctx.config.idleTimeoutSeconds ctx.config.closeGraceSeconds
  -- What the client sent past the end of this request's body, if anything: a
  -- pipelined request.  It is not relayed, and the client's connection is closed
  -- after this response so that it sends it again rather than have it lost.
  let clientExcess ← IO.mkRef body.excess
  -- One attempt on one connection: `none` if it was dead before answering.
  let attempt (origin : Net.Stream) : IO (Option Relayed) := do
    if !(← sendHead origin head body) then return none
    let after ← relayBody job.client origin job.wire.framing body
    if after.size > 0 then clientExcess.set after
    -- A client whose pipelined bytes were dropped is told the connection ends here, so it
    -- sends that request again rather than wait for an answer that is not coming.
    relayResponse ctx origin job.client outgoing.method requestId
      (clientCloses || (← clientExcess.get).size > 0) started
  let retryable := idempotent outgoing.method && body.framingDone
  let pooled ← if pooling && retryable then ctx.pool.take? key else pure none
  let viaFresh : IO (Net.Stream × Relayed) := do
    let fresh ← openFresh
    match ← (try attempt fresh catch e => do fresh.close; throw e) with
    | some r => pure (fresh, r)
    | none => do fresh.close; throw (IO.userError "the origin closed before responding")
  let (origin, relayed) ← match pooled with
    | some origin => do
      -- Only a clean end before any answer counts as a dead idle connection; a
      -- read error after the request went out is not evidence the origin did not
      -- act on it.
      let r ← try attempt origin catch e => do origin.close; throw e
      match r with
      | some r => pure (origin, r)
      | none => do origin.close; viaFresh
    | none => viaFresh
  if pooling && relayed.clean && !relayed.originCloses then
    ctx.pool.put key origin
  else origin.close
  let more := relayed.clean && !clientCloses && (← clientExcess.get).size == 0
  return (some relayed.status, more)

/-- Forward a request for a host no manifest claims, which the configuration's
`passthrough` lets through: no policy, no credential, nothing stripped but the
proxy's own header.  The client's own `Authorization` is left alone — it is a
credential for that host which the client already holds, not one of ours; one that carried the
kleis token was removed where the token was read (`Proxy.withoutTokenField`).

The token is still checked for revocation and expiry, so that revoking a job's
token ends everything it can do through this proxy, passthrough included. -/
private def forwardBlind (ctx : Context) (job : Job) (bare : Model.Request)
    (requestId : String) (now : Nat) : IO Bool := do
  if let .error e ← tokenHolds ctx job.token then
    refuse job.client 407 requestId s!"the token was not accepted: {e}"
    return false
  if !ctx.config.passesPort bare.port then
    refuse job.client 403 requestId s!"passthrough is not allowed to port {bare.port}"
    return false
  let (body, _) ← try
      readBodyPrefix job.client job.wire.framing .opaque job.pipelined 0
    catch e => do
      refuse job.client 400 requestId (toString e)
      return false
  let outgoing := { bare with
    headers := Http.Headers.removeAll bare.headers ["proxy-authorization", "x-kleis-token"] }
  let record : AuditRecord := {
    time := now, requestId, method := bare.method, url := bare.url
    clientIp := job.clientIp, service := "passthrough", manifestVersion := ""
    grant := "", grantVersion := ""
    revocationIds := (Biscuit.revocationIdentifiers job.token).map Bytes.toHex
    allowed := true, outcome := "passthrough", facts := []
    credential := none, status := none }
  let started ← IO.mkRef false
  let (status, more) ← try
      sendUpstream ctx job outgoing body requestId started
        (allow := some fun a => ctx.config.passthroughInternal || !Net.Tcp.isInternal a)
    catch e => do
      if ctx.config.audit then
        ctx.audit.append { record with outcome := s!"passthrough, upstream failure: {e}" }
      if !(← started.get) then
        refuse job.client 502 requestId s!"the origin could not be reached: {e}"
      return false
  if ctx.config.audit then ctx.audit.append { record with status }
  return more

/-- Attach the credential an authorization chose, and return the request as it is to be sent
with the credential's name and fingerprint for the audit record.  This is the only place a
secret is read, and it needs the value the authorizer produced. -/
def attachCredential (ctx : Context) (manifest : Service.Manifest) (grant : Policy.Grant)
    (request : Model.Request) (authorized : Policy.AuthorizedRequest) :
    IO (Model.Request × Option (String × String)) := do
  match authorized.credential with
  | some credentialName =>
    if request.scheme != "https" && !manifest.credential.allowPlaintext then
      throw (IO.userError s!"the credential `{credentialName}` is only sent over https")
    if manifest.mayCredentialReach request.host then do
      let declared ← ctx.declared.get
      let some credentialRecord ← match declared.find? (·.name == credentialName) with
          | some r => pure (some r)
          | none => Credential.load? credentialName
        | throw (IO.userError (Policy.Rejection.noCredential credentialName).toString)
      -- A grant naming a credential of another service — a typo in a route — must
      -- not send, say, a cloud key to GitHub.
      if credentialRecord.service != manifest.name then
        throw (IO.userError s!"the credential `{credentialName}` is for `{credentialRecord.service}`, not `{manifest.name}`")
      if let some e := credentialRecord.formatRefusal? ctx.config.requireFormat then
        throw (IO.userError e)
      let secret ← Credential.resolve ctx.credentials ctx.clientCtx credentialRecord
        grant.narrow
        authorized.owner
      match Credential.bind authorized secret with
      | .ok r => pure (r, some (credentialName, secret.fingerprint))
      | .error e => throw (IO.userError e.toString)
    else
      -- A host the manifest claims but the credential is not bound to is
      -- proxied without it, rather than refused: the request is still the
      -- client's to make, it just does not get to spend anything.
      pure (Credential.stripOnly authorized, none)
  -- A grant that chose no credential for this request — an anonymous
  -- grant, or a route to none — forwards what the client sent, minus
  -- anything that could carry a credential of its own.
  | none => pure (Credential.stripOnly authorized, none)

/-! ## Holding a request for approval -/

/-- The page an approver opens for a held request. -/
def approvalPage (ctx : Context) (id : String) : String :=
  s!"{ctx.config.approvalOrigin}/.kleis/approve/{id}"

/-- Where the bearer polls a held request: the proxy's own address, with its token. -/
def approvalPoll (ctx : Context) (id : String) : String :=
  s!"http://{ctx.config.listenAuthority}/.kleis/v1/approvals/{id}"

/-- An audit record about an approval, apart from any one request: an event on a held request
after the one that held it. -/
def approvalAudit (h : Approval.Held) (now : Nat) (event : String) (outcome : String)
    (who : Option (String × String) := none) (status : Option Nat := none)
    (credential : Option (String × String) := none) (requestId : String := h.requestId) :
    AuditRecord :=
  { time := now, requestId, method := h.request.method, url := h.request.url
    clientIp := h.clientIp, service := h.service, manifestVersion := "", grant := h.grant
    grantVersion := "", revocationIds := h.revocationIds
    allowed := event == "approved" || event == "executed", outcome, facts := []
    credential, status
    approval := some (.obj ([("id", .str h.id), ("event", .str event),
      ("digest", .str h.digest)] ++ match who with
        | some (name, key) => [("by", .str name), ("key", .str key)]
        | none => [])) }

/-- Tell somebody a request is waiting: a log line always, and the configured `notify`
command, if any, with a JSON description on standard input.  The command runs in its own task
and its failure is logged, never the bearer's problem. -/
def notifyHeld (ctx : Context) (h : Approval.Held) : IO Unit := do
  let page := approvalPage ctx h.id
  let stderr ← IO.getStderr
  let expiry := (LeanBiscuit.Time.formatRfc3339 h.expires).getD (toString h.expires)
  stderr.putStrLn s!"kleis: approval {h.id} pending until {expiry}: {h.oneLine} — {page}"
  stderr.flush
  match ctx.config.approvals.notify with
  | [] => pure ()
  | cmd :: args =>
    let description := Json.render (.obj [
      ("id", .str h.id), ("url", .str page), ("method", .str h.request.method),
      ("host", .str h.request.authority), ("path", .str h.request.path),
      ("service", .str h.service), ("grant", .str h.grant), ("bearer", .str h.bearer),
      ("expires", .num (toString h.expires)), ("summary", .str h.oneLine)])
    let _ ← IO.asTask (prio := .dedicated) do
      try
        let child ← IO.Process.spawn { cmd, args := args.toArray, stdin := .piped
                                       stdout := .null, stderr := .inherit }
        let (stdin, child) ← child.takeStdin
        stdin.putStr description
        stdin.flush
        let code ← child.wait
        if code != 0 then
          stderr.putStrLn s!"kleis: approval {h.id}: the notify command exited with {code}"
      catch e =>
        stderr.putStrLn s!"kleis: approval {h.id}: the notify command failed: {e}"
      stderr.flush

/-- What the bearer is told about a held request.  A refusal — `403` — because the request
was not sent, and a client that does not know about approvals must not take it for the
origin's answer; with the approval id and where to poll in the body and in headers. -/
def respondHeld (ctx : Context) (client : Net.Stream) (requestId : String) (h : Approval.Held)
    (again : Bool) : IO Unit := do
  let poll := approvalPoll ctx h.id
  let body := s!"kleis: this request is held for approval{if again then " (already, as " ++ h.id ++ ")" else ""}: \
    it has not been sent, and will be sent once — and only once — a person approves it \
    with a security key.\n\napproval {h.id}\nstatus   {h.status.name}\nexpires  {h.expires}\n\
    digest   {h.digest}\npoll     GET {poll} (with this token)\n\n\
    Do not send the request again; poll for its result instead.\n\nrequest {requestId}\n"
  try
    client.write (Http.simpleResponse 403 "text/plain; charset=utf-8" body
      #[("x-kleis-request-id", requestId), ("x-kleis-approval", h.id),
        ("x-kleis-approval-status", h.status.name), ("x-kleis-approval-poll", poll)])
  catch _ => pure ()

/-- Delete the held requests done with longer ago than `approvals.retention`, and say so in the
audit log. -/
def purgeApprovals (ctx : Context) (metas : List Approval.Meta) (now : Nat) : IO Unit := do
  for h in ← Approval.purge metas now ctx.config.approvals.retention do
    if ctx.config.audit then
      let was := if h.status == .pending then "expired" else h.status.name
      ctx.audit.append (approvalAudit h now "purged" s!"deleted, {was}, after the retention period")

/-- Whether an identity still has a valid token (`Token.liveRecordOf?`), against the revocations
in force now. -/
def identityLive (ctx : Context) (now : Nat) (identity : String) : IO Bool := do
  return (← Token.liveRecordOf? identity (← ctx.revocations.get).ids now).isSome

/-- Withdraw a held request that can never be sent — its token revoked as compromised, or revoked
or past its own expiry and, for one bound to an identity, no other token of the identity valid
either — if it is
pending (`Approval.voidIfDead`), and audit that once.  The record as it now stands. -/
def voidIfDead (ctx : Context) (id : String) (now : Nat) : IO (Option Approval.Held) := do
  let revocations ← ctx.revocations.get
  match ← Approval.voidIfDead id revocations.ids now (identityLive ctx now)
      revocations.compromised with
  | none => return none
  | some (h, justVoided) =>
    if justVoided && ctx.config.audit then
      ctx.audit.append (approvalAudit h now "withdrawn"
        s!"withdrawn: {(h.result.bind (·.error)).getD "its token is no longer valid"}")
    return some h

/-- Withdraw every pending held request that can never be sent (`voidIfDead`): run when tokens
are revoked, so that nothing waits — or is shown to an approver as waiting — for a decision that
could never send it.  Reading a record does the same for that record (`Proxy.current`), so one
this misses is withdrawn the first time anything looks at it.  Whether an identity has a valid
token is looked up once per identity. -/
def voidDeadApprovals (ctx : Context) (metas : List Approval.Meta) (now : Nat) : IO Unit := do
  let revocations ← ctx.revocations.get
  let revoked := revocations.ids
  let compromised := revocations.compromised
  let mut known : List (String × Bool) := []
  for m in metas do
    if m.status == .pending && now < m.expires &&
        (m.ownTokenDead? revoked now compromised).isSome then
      -- Revoked as compromised, it is withdrawn whatever the identity has.
      let live ← match m.identity, m.compromisedWhy? compromised with
        | none, _ | _, some _ => pure false
        | some i, none => match known.lookup i with
          | some b => pure b
          | none => do
            let b ← identityLive ctx now i
            known := (i, b) :: known
            pure b
      if (m.deadToken? revoked now live compromised).isSome then
        try discard (voidIfDead ctx m.id now) catch _ => pure ()

/-- Hold a request an `approve` policy matched: read the rest of its body, keep it whole with
the token that made it, tell somebody, and tell the bearer.  Nothing is sent upstream.

The same bearer sending the same bytes again while the first is pending gets the first
approval back rather than a second one, so that a client retrying on the refusal does not
turn one approval into several. -/
def hold (ctx : Context) (job : Job) (requestId : String) (now : Nat) (request : Model.Request)
    (body : BodyPrefix) (manifest : Service.Manifest) (choice : Policy.Choice)
    (pending : Policy.PendingRequest) (auditRecord : AuditRecord) : IO Unit := do
  let entity ← match ← readRest job.client job.wire.framing body ctx.config.approvals.maxBody with
    | .ok e => pure e
    | .error e => do
      refuse job.client 413 requestId s!"held for approval, but cannot be kept: {e}"
      if ctx.config.audit then
        ctx.audit.append { auditRecord with allowed := false, outcome := s!"not held: {e}" }
      return
  -- What the token rides on is kept apart (`Held.token`), and what is the client's own
  -- credential is not kept at all; neither is ever sent upstream.
  let full := { request with
    headers := Http.Headers.removeAll request.headers
      ["proxy-authorization", "x-kleis-token", "authorization"]
    bodyPrefix := entity, bodyComplete := true, bodySize := some entity.size }
  let digest := Bytes.toHex (Approval.digest full)
  let revocationIds := choice.outcome.revocationIds
  -- Only the records' metadata is read here, never the requests: there may be many, and
  -- their bodies large.
  let metas ← Approval.listMeta
  purgeApprovals ctx metas now
  voidDeadApprovals ctx metas now
  -- The same bearer: the token that held it, an attenuation of it, or — bound to the identity
  -- — another unattenuated token of the same identity (`Caller.sees`).
  let asker : Approval.Caller := { revocationIds, identity := Token.ownIdentity? job.token }
  let existing ← match metas.find? fun m =>
      m.waiting now && asker.sees m.revocationIds m.identity && m.digest == digest with
    | some m => Approval.load? m.id
    | none => pure none
  if let some h := existing then
    respondHeld ctx job.client requestId h true
    if ctx.config.audit then
      ctx.audit.append { auditRecord with
        allowed := false
        outcome := s!"held again as approval {h.id}: " ++ choice.reason
        approval := some (.obj [("id", .str h.id), ("event", .str "held-again"),
                                ("digest", .str digest)]) }
    return
  let id ← Approval.freshId
  let held : Approval.Held := {
    id, requestId, created := now, expires := now + ctx.config.approvals.ttl
    status := .pending, service := manifest.name, grant := choice.grant.name
    policy := pending.policy, credential := pending.credential
    token := Token.print job.token, revocationIds
    bearer := (Token.bearerOf? job.token).getD "", clientIp := job.clientIp
    request := full, digest
    tokenExpires := Token.expiryOf? job.token, identity := Token.ownIdentity? job.token }
  if !(← Approval.createWithin held now ctx.config.approvals.maxPending) then
    let e := s!"held for approval, but {ctx.config.approvals.maxPending} requests of this \
      token's already wait for a decision; withdraw one, or wait for them to be decided"
    refuse job.client 429 requestId e
    if ctx.config.audit then
      ctx.audit.append { auditRecord with allowed := false, outcome := s!"not held: {e}" }
    return
  if ctx.config.audit then
    ctx.audit.append { auditRecord with
      allowed := false
      outcome := s!"held for approval {id}: " ++ choice.reason
      approval := some (.obj [("id", .str id), ("event", .str "held"), ("digest", .str digest)]) }
  notifyHeld ctx held
  respondHeld ctx job.client requestId held false

/-- Forward one request.  Returns whether the connection may carry another. -/
def forward (ctx : Context) (job : Job) : IO Bool := do
  let requestId ← ctx.nextRequestId
  let registry ← ctx.registry.get
  let now ← Store.now

  -- Build the normalized request, without a body yet.
  let bare ← match Model.Request.ofWire job.wire job.scheme job.tunnel ByteArray.empty true with
    | .ok r => pure r
    | .error e => do refuse job.client 400 requestId e; return false

  -- Which service, and which of the token's grants may decide for it.
  let result : Except Policy.Rejection (Service.Manifest × List Policy.Grant) :=
    match registry.forHost? bare.host with
    | none => .error (.unknownHost bare.host)
    | some manifest => do
      let grants ← Policy.candidates registry job.token manifest bare.host
      pure (manifest, grants)
  let (manifest, grants) ← match result with
    | .error (.unknownHost host) => do
      if ctx.config.passes host then return (← forwardBlind ctx job bare requestId now)
      else
        refuse job.client 403 requestId (Policy.Rejection.unknownHost host).toString
        if ctx.config.audit then
          ctx.audit.append {
            time := now, requestId, method := bare.method, url := bare.url
            clientIp := job.clientIp, service := "", manifestVersion := ""
            grant := ",".intercalate (Token.grantsOf job.token), grantVersion := ""
            revocationIds := (Biscuit.revocationIdentifiers job.token).map Bytes.toHex
            allowed := false, outcome := (Policy.Rejection.unknownHost host).toString
            facts := [], credential := none, status := none }
        return false
    | .error r => do
      refuse job.client 403 requestId r.toString
      -- An audit record even here: a request that never reached a policy is
      -- still a request somebody made with a valid token.
      if ctx.config.audit then
        ctx.audit.append {
          time := now, requestId, method := bare.method, url := bare.url
          clientIp := job.clientIp, service := "", manifestVersion := ""
          grant := ",".intercalate (Token.grantsOf job.token), grantVersion := ""
          revocationIds := (Biscuit.revocationIdentifiers job.token).map Bytes.toHex
          allowed := false, outcome := r.toString, facts := []
          credential := none, status := none }
      return false
    | .ok v => pure v

  -- Read as much of the body as the decoder wants.
  let decoder := manifest.decoderOfHeaders job.wire.headers bare
  let cap := min manifest.maxDecodePrefix ctx.config.maxDecodePrefix
  let (body, decoded) ← try
      readBodyPrefix job.client job.wire.framing decoder job.pipelined cap
    catch e => do
      refuse job.client 400 requestId (toString e)
      return false

  let request := { bare with
    bodyPrefix := body.entity, bodyComplete := body.complete
    bodySize := match job.wire.framing with | .length n => some n | _ => none }

  -- Decide, one grant at a time.
  let revocations ← ctx.revocations.get
  let remembered ← ctx.memory.factsFor job.token
  let choice := Policy.choose grants fun grant => {
    request
    body := Policy.Body.classify decoder.configured (job.wire.framing != .empty) decoded
    manifest, grant, token := job.token, revoked := revocations.ids
    now, clientIp := job.clientIp, requestId, remembered }
  let grant := choice.grant
  let outcome := choice.outcome

  let mut auditRecord : AuditRecord := {
    time := now, requestId, method := request.method, url := request.url
    clientIp := job.clientIp, service := manifest.name
    manifestVersion := manifest.version, grant := grant.name
    grantVersion := grant.version, revocationIds := outcome.revocationIds
    allowed := outcome.allowed, outcome := choice.reason, facts := outcome.facts
    credential := none, status := none }

  if let some pending := outcome.pending then
    hold ctx job requestId now request body manifest choice pending auditRecord
    return false

  match outcome.authorized with
  | none => do
    refuse job.client 403 requestId choice.reason
    -- A refusal is the thing an operator most often has to explain, so the
    -- facts behind one can be turned on without turning on everything.
    if (← IO.getEnv "KLEIS_DEBUG_FACTS").isSome then
      for f in outcome.facts do
        let h ← IO.getStderr
        h.putStrLn s!"kleis: {requestId}: fact {f}"
      (← IO.getStderr).flush
    if ctx.config.audit then ctx.audit.append auditRecord
    return false
  | some authorized => do
    -- Attach the credential.  This is the only place a secret is read, and it
    -- needs the value the authorizer produced.
    let outgoing ← try
        let (r, spent) ← attachCredential ctx manifest grant request authorized
        auditRecord := { auditRecord with credential := spent }
        pure r
      catch e => do
        refuse job.client 502 requestId s!"the credential could not be obtained: {e}"
        if ctx.config.audit then
          ctx.audit.append { auditRecord with allowed := false, outcome := toString e }
        return false

    -- Forward.
    -- The audit record first: the request has gone upstream on a credential, and
    -- that is recorded whatever happens to the client.  An error response only if
    -- the client has seen none of a response yet; otherwise it would be written
    -- into the middle of a body.
    let started ← IO.mkRef false
    let (status, more) ← try
        sendUpstream ctx job outgoing body requestId started
      catch e => do
        if ctx.config.audit then
          ctx.audit.append { auditRecord with outcome := s!"upstream failure: {e}" }
        if !(← started.get) then
          refuse job.client 502 requestId s!"the origin could not be reached: {e}"
        return false

    -- What a route asked to be remembered once this succeeded: the repository a
    -- token created, so that the same token may push to it next.  Only on a 2xx,
    -- so a creation GitHub refused leaves nothing behind.
    if let some s := status then
      if 200 ≤ s && s < 300 then
        let facts := manifest.remember request decoded
        if !facts.isEmpty then ctx.memory.add job.token facts
    if ctx.config.audit then ctx.audit.append { auditRecord with status }
    -- The client's connection carries another request when this one ended
    -- where its framing said; a refusal always closes it (`Http.simpleResponse`).
    return more

end Proxy
end Kleis
