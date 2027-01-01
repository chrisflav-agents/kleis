import Kleis.Approval.Held
import Kleis.Store
import Std.Sync.Mutex

/-!
# Where approvals are kept

```
$data/approvals/<id>.json            one held request, owner-only
$data/approvals/<id>.meta            what is known of it without reading the request (`Meta`)
$data/approvals/enrol/<hash>.json    a pending enrolment, by the SHA-256 of its code
$data/approvers.json                 the keys that may approve
```

Every change to a held request goes through `transition`, which reads the record, applies a
pure step and writes it back under one process-wide lock.  The step that sends a request —
`pending` to `approved` — is one of these, so two taps racing for one request cannot both get
past it: the second reads `approved` and is refused.  That, and writing `approved` before
anything is sent, is what "exactly once" stands on; the daemon is the only writer.
-/

namespace Kleis
namespace Approval

open LeanBiscuit

/-- The one lock every change to an approval record is made under. -/
initialize lock : Std.Mutex Unit ← Std.Mutex.new ()

/-- Where held requests are kept. -/
def dir : IO System.FilePath := do return (← Dirs.data) / "approvals"

/-- Where pending enrolments are kept. -/
def enrolDir : IO System.FilePath := do return (← dir) / "enrol"

/-- The registered keys. -/
def approversFile : IO System.FilePath := do return (← Dirs.data) / "approvers.json"

/-- The keys' signature counters, by credential id, apart from the keys themselves: the daemon
moves a counter on every tap, and if it rewrote `approvers.json` to do so it could put back a
key that `kleis approver remove` had just taken out. -/
def countersFile : IO System.FilePath := do return (← dir) / "counters.json"

/-- The counters, by credential id (hex). -/
private def loadCounters : IO (List (String × Nat)) := do
  match ← Store.read? (← countersFile) with
  | none => return []
  | some text =>
    match Json.parse text with
    | .ok (.obj fields) => return fields.filterMap fun (k, v) => (Json.asInt? v).map (k, ·.toNat)
    | _ => return []

/-- Whether a string is an approval id: 32 lowercase hexadecimal digits.  Checked before an
id from a URL is made into a path. -/
def validId (id : String) : Bool :=
  id.length == 32 && id.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- A fresh approval id. -/
def freshId : IO String := Store.randomId 16

/-- The file of an approval. -/
def fileOf (id : String) : IO System.FilePath := do return (← dir) / s!"{id}.json"

/-- What is known of a held request without reading it: enough to find a bearer's, to count
them and to clear them out — not the request, whose body may be megabytes.  Written beside the
record whenever the record is (`save`), so it says what the record says. -/
structure Meta where
  id : String
  status : Status
  created : Nat
  expires : Nat
  decidedAt : Option Nat
  revocationIds : List String
  digest : String
  tokenExpires : Option Nat := none
  identity : Option String := none
  deriving Inhabited

/-- A record's metadata. -/
def Held.meta (h : Held) : Meta :=
  { id := h.id, status := h.status, created := h.created, expires := h.expires
    decidedAt := h.decidedAt, revocationIds := h.revocationIds, digest := h.digest
    tokenExpires := h.tokenExpires, identity := h.identity }

/-- The metadata, as it is stored. -/
def Meta.toJson (m : Meta) : Json :=
  .obj [("id", .str m.id), ("status", .str m.status.name),
        ("created", .num (toString m.created)), ("expires", .num (toString m.expires)),
        ("decided_at", match m.decidedAt with | some t => .num (toString t) | none => .null),
        ("revocation_ids", .arr (m.revocationIds.map Json.str)), ("digest", .str m.digest),
        ("token_expires", match m.tokenExpires with | some t => .num (toString t) | none => .null),
        ("identity", match m.identity with | some i => .str i | none => .null)]

/-- The metadata, read back. -/
def Meta.ofJson (j : Json) : Option Meta := do
  let id ← j.str? "id"
  let status ← (j.str? "status") >>= Status.ofName?
  pure { id, status, created := ((j.int? "created").getD 0).toNat
         expires := ((j.int? "expires").getD 0).toNat
         decidedAt := (j.int? "decided_at").map (·.toNat)
         revocationIds := (j.arr? "revocation_ids").filterMap Json.asString?
         digest := (j.str? "digest").getD ""
         tokenExpires := (j.int? "token_expires").map (·.toNat)
         identity := j.str? "identity" }

/-- Whether nothing more will happen to it: a final status, or pending past its time. -/
def Meta.done (m : Meta) (now : Nat) : Bool :=
  m.status.final || (m.status == .pending && now ≥ m.expires)

/-- Whether it waits for a decision. -/
def Meta.waiting (m : Meta) (now : Nat) : Bool := m.status == .pending && now < m.expires

/-- What a request withdrawn because its token was revoked says, as its result's error. -/
def tokenRevoked : String := "this request's token has been revoked"

/-- What a request withdrawn because its token expired says, as its result's error. -/
def tokenExpired : String := "this request's token has expired"

/-- What a request withdrawn because its token was revoked as compromised says, as its result's
error, with the reason given (`Token.revokeCompromised`). -/
def tokenCompromised (reason : String) : String :=
  s!"this request's token has been revoked as compromised: {reason}"

/-- Whether the token that made a record was revoked as compromised — any of its revocation ids
is listed in `compromised` (`Token.Revocations.compromised`), so an attenuation of such a token
is too — and why, if it was. -/
def Meta.compromisedWhy? (m : Meta) (compromised : List (String × String)) : Option String :=
  (compromised.find? fun (id, _) => m.revocationIds.contains id).map (tokenCompromised ·.2)

/-- Whether the token that made a pending record is dead: revoked as compromised
(`compromisedWhy?`), revoked — any of its revocation ids is in `revoked` — or past its own
expiry.  Why, if it is. -/
def Meta.ownTokenDead? (m : Meta) (revoked : List String) (now : Nat)
    (compromised : List (String × String) := []) : Option String :=
  if let some why := m.compromisedWhy? compromised then some why
  else if m.revocationIds.any revoked.contains then some tokenRevoked
  else match m.tokenExpires with
    | some t => if now ≥ t then some tokenExpired else none
    | none => none

/-- What a request says, as its result's error, when its token is dead (`why`) and no other
token of its identity is valid either. -/
def identityGone (why : String) : String :=
  s!"{why}, and no other token of the same identity is valid: whoever asked for it holds no \
    token any more"

/-- Why a pending record can never be sent, whatever anyone decides.

A record made by a token with an identity (`Held.identity`) is bound to the identity: it waits
while the token that made it, or any other token of the identity, is valid — `identityLive`
says whether one is — so that a bearer whose token is rotated does not lose what it asked for.
Only once no token of the identity is valid can it never be sent.

A record made by a token without one — attenuated, or with an unnamed bearer — is bound to that
token, and can never be sent once the token is revoked or past its own expiry
(`ownTokenDead?`).  Either way a tap would decide it again and refuse it, so it does not wait
for one.

A record whose token was revoked as compromised (`compromised`, `compromisedWhy?`) can never be
sent either, bound to an identity or not: whoever holds the token is not known to be whoever the
identity stands for, and what it asked for is not asked for by them. -/
def Meta.deadToken? (m : Meta) (revoked : List String) (now : Nat)
    (identityLive : Bool := false) (compromised : List (String × String) := []) :
    Option String :=
  if let some why := m.compromisedWhy? compromised then some why
  else match m.ownTokenDead? revoked now, m.identity with
    | none, _ => none
    | some why, none => some why
    | some why, some _ => if identityLive then none else some (identityGone why)

/-- Where a record stands as it is read now, without writing anything: a pending one past its
time is `expired`, and one that can never be sent (`Meta.deadToken?`) is `withdrawn`, with why.
For a reader that is not the daemon, which alone writes records (`kleis approval list`). -/
def Held.standing (h : Held) (revoked : List String) (now : Nat) (identityLive : Bool := false)
    (compromised : List (String × String) := []) : Status × Option String :=
  if h.status != .pending then (h.status, h.result.bind (·.error))
  else if h.expiredAt now then (.expired, none)
  else match h.meta.deadToken? revoked now identityLive compromised with
    | some why => (.withdrawn, some why)
    | none => (.pending, none)

/-- When it was done with, for `retention`: when it was decided, or else when it expired. -/
def Meta.doneAt (m : Meta) : Nat := m.decidedAt.getD m.expires

/-- The file of an approval's metadata. -/
def metaFileOf (id : String) : IO System.FilePath := do return (← dir) / s!"{id}.meta"

/-- Every record's metadata, oldest first.  Only the small files are read; a record written
before there were any is read whole, once per listing, until it is next saved. -/
def listMeta : IO (List Meta) := do
  let files ← Store.listFiles (← dir) "json"
  let mut out : Array Meta := #[]
  for f in files do
    let id := (f.fileStem.getD "")
    if !validId id then continue
    let fromMeta ← match ← Store.read? (← metaFileOf id) with
      | some text => pure ((Json.parse text).toOption >>= Meta.ofJson)
      | none => pure none
    match fromMeta with
    | some m => out := out.push m
    | none =>
      if let some text ← Store.read? f then
        if let .ok h := Json.parse text >>= Held.ofJson then out := out.push h.meta
  return (out.qsort (fun a b => a.created < b.created)).toList

/-- A record's two files, rendered and ready to write.  The record holds the request's body
(and later the origin's answer), which can be megabytes, so it is rendered before `lock` is
taken and only written under it. -/
structure Rendered where
  /-- Which record. -/
  id : String
  /-- The record's file. -/
  record : Bytes
  /-- Its metadata's file. -/
  metadata : Bytes

/-- Render a record's files. -/
def Rendered.of (h : Held) : Rendered :=
  { id := h.id, record := Bytes.ofString (Json.render h.toJson)
    metadata := Bytes.ofString (Json.render h.meta.toJson) }

/-- Write a rendered record. -/
def Rendered.save (r : Rendered) : IO Unit := do
  Store.writeSecret (← fileOf r.id) r.record
  Store.writeSecret (← metaFileOf r.id) r.metadata

/-- Write a record. -/
def save (h : Held) : IO Unit := (Rendered.of h).save

/-- A record's file, read. -/
private def parseRecord (id text : String) : IO Held :=
  match Json.parse text >>= Held.ofJson with
  | .ok h => return h
  | .error e => throw (IO.userError s!"the approval record {id} does not read: {e}")

/-- Read a record, if there is one by that id. -/
def load? (id : String) : IO (Option Held) := do
  if !validId id then return none
  match ← Store.read? (← fileOf id) with
  | none => return none
  | some text => return some (← parseRecord id text)

/-- Every record, oldest first. -/
def list : IO (List Held) := do
  let files ← Store.listFiles (← dir) "json"
  let mut out : Array Held := #[]
  for f in files do
    if let some text ← Store.read? f then
      if let .ok h := Json.parse text >>= Held.ofJson then out := out.push h
  return (out.qsort (fun a b => a.created < b.created)).toList

/-- Change a record: read it, apply `step`, write what it returns — all under `lock`.  `none`
if there is no such record; the step's error, with nothing written, if it refuses.

The record is read and parsed once before the lock is taken; under it, the file is read again,
and only parsed again if it is no longer what was parsed.  Comparing the text is a copy's work,
where parsing a record that holds a body of megabytes is much more, and every other change to
every record waits for whatever is done under the lock. -/
def transition (id : String) (step : Held → Except String Held) :
    IO (Option (Except String Held)) := do
  if !validId id then return none
  let file ← fileOf id
  let before ← Store.read? file
  let parsed ← match before with
    | some text => try some <$> parseRecord id text catch _ => pure none
    | none => pure none
  lock.atomically do
    let some text ← Store.read? file | return none
    let h ← match before, parsed with
      | some b, some h => if b == text then pure h else parseRecord id text
      | _, _ => parseRecord id text
    match step h with
    | .error e => return some (.error e)
    | .ok h' =>
      save h'
      return some (.ok h')

/-- Write a new record, under the lock. -/
def create (h : Held) : IO Unit := do
  let rendered := Rendered.of h
  lock.atomically rendered.save

/-- Write a new record, under the lock, unless `max` requests already wait for a decision for
tokens sharing its authority block — that is, for the token it was issued as and everything
derived or attenuated from it, which a bearer can make as many of as it likes — or for its
identity, whose requests outlive each of its tokens and so would otherwise add up over its
rotations.  Whether it was written.  The record is rendered first (`Rendered`): under the lock
are only the count and the write. -/
def createWithin (h : Held) (now max : Nat) : IO Bool := do
  let rendered := Rendered.of h
  lock.atomically do
    let root := h.revocationIds.head?
    let waiting := (← listMeta).filter fun m =>
      m.waiting now && ((root.isSome && m.revocationIds.head? == root) ||
        (h.identity.isSome && m.identity == h.identity))
    if waiting.length ≥ max then return false
    rendered.save
    return true

/-- Delete the records done with `retention` seconds ago or more.  Each is read whole and
checked again under the lock before it goes, so metadata that is somehow behind its record
never deletes one still in play.  Returns the records deleted. -/
def purge (metas : List Meta) (now retention : Nat) : IO (List Held) := do
  let mut gone : List Held := []
  for m in metas do
    if !(m.done now && now ≥ m.doneAt + retention) then continue
    let deleted ← lock.atomically do
      match ← (try load? m.id catch _ => pure none) with
      | none => return none
      | some h =>
        if !(h.meta.done now && now ≥ h.meta.doneAt + retention) then return none
        IO.FS.removeFile (← fileOf h.id)
        try IO.FS.removeFile (← metaFileOf h.id) catch _ => pure ()
        return some h
    if let some h := deleted then gone := h :: gone
  return gone.reverse

/-- A pending record whose time has passed becomes `expired`.  Returns the record as it now
stands, and whether this call expired it (so the caller audits that once). -/
def expireIfDue (id : String) (now : Nat) : IO (Option (Held × Bool)) := do
  match ← load? id with
  | none => return none
  | some h =>
    if h.status != .pending || !h.expiredAt now then return some (h, false)
    match ← transition id (fun h =>
        if h.status == .pending && h.expiredAt now then .ok { h with status := .expired }
        else .error "no longer pending") with
    | some (.ok h') => return some (h', true)
    | _ => return (← load? id).map (·, false)

/-- A pending record that can never be sent (`Meta.deadToken?`) becomes `withdrawn`, with why as
its result's error.  `identityLive` is asked, for a record bound to an identity whose own token
is dead, whether another token of the identity is valid; `compromised` lists the tokens revoked
as compromised, whose records are withdrawn whatever it says.  One whose own time has passed is
left to `expireIfDue`.  Returns the record as it now stands, and whether this call withdrew it
(so the caller audits that once). -/
def voidIfDead (id : String) (revoked : List String) (now : Nat)
    (identityLive : String → IO Bool := fun _ => pure false)
    (compromised : List (String × String) := []) : IO (Option (Held × Bool)) := do
  match ← load? id with
  | none => return none
  | some h =>
    let live (h : Held) : IO Bool :=
      match h.status == .pending, h.meta.ownTokenDead? revoked now compromised, h.identity with
      | true, some _, some i => identityLive i
      | _, _, _ => pure false
    let dead (h : Held) (live : Bool) := if h.status != .pending || h.expiredAt now then none
      else h.meta.deadToken? revoked now live compromised
    let isLive ← live h
    if (dead h isLive).isNone then return some (h, false)
    match ← transition id (fun h' =>
        -- Asked again of the record as the lock finds it, with its identity taken to have no
        -- valid token (`false`) rather than looked up again: the step under the lock is pure,
        -- and `identityLive` found none a moment ago.  This fails safe.  If a token of the
        -- identity was issued in between, the record is withdrawn anyway, which is what it
        -- would have been had the lookup come a moment earlier; the bearer asks again.  Taking
        -- `false` can only withdraw a record, never keep one that is dead: the record as found
        -- under the lock is withdrawn only if it is still pending, not past its time, and its
        -- own token is dead.
        match dead h' false with
        | some why => .ok { h' with status := .withdrawn, result := some { error := some why } }
        | none => .error "no longer pending") with
    | some (.ok h') => return some (h', true)
    | _ => return (← load? id).map (·, false)

/-- What a record interrupted mid-send says. -/
def interrupted : String :=
  "kleisd stopped while this request was being sent; whether the origin acted on it \
  is unknown, and it is not sent again"

/-- On startup: a record left `approved` was being sent when the daemon stopped, and whether
the origin acted on it is unknown.  It is marked `failed` with that said, never sent again.
Returns the ids marked. -/
def recoverInterrupted : IO (List String) := do
  let mut marked : List String := []
  for h in ← list do
    if h.status == .approved then
      let _ ← transition h.id fun h =>
        if h.status != .approved then .error "moved on"
        else
          let r : Result := { error := some interrupted }
          .ok { h with status := .failed, result := some r }
      marked := h.id :: marked
  return marked.reverse

/-! ## Approvers -/

/-- The registered keys. -/
def loadApprovers : IO (List Approver) := do
  match ← Store.read? (← approversFile) with
  | none => return []
  | some text =>
    match Json.parse text with
    | .ok (.arr items) =>
      let counters ← loadCounters
      items.mapM fun j => match Approver.ofJson j with
        | .ok a =>
          let seen := ((counters.find? (·.1 == a.idHex)).map (·.2)).getD 0
          pure { a with signCount := (max a.signCount.toNat seen).toUInt32 }
        | .error e => throw (IO.userError s!"approvers.json: {e}")
    | .ok _ => throw (IO.userError "approvers.json is not an array")
    | .error e => throw (IO.userError s!"approvers.json does not read: {e}")

/-- Write the registered keys. -/
def saveApprovers (as : List Approver) : IO Unit := do
  Store.writeSecret (← approversFile) (Bytes.ofString (Json.render (.arr (as.map (·.toJson)))))

/-- Record an approver's signature counter after a tap, under the lock, never lowering it.  Only the counter
file is written; the list of keys is the operator's. -/
def updateApprover (a : Approver) : IO Unit :=
  lock.atomically do
    -- The larger of the two: a tap that verified against an older counter and finishes last
    -- must not move the counter back past one already seen.
    let stored := (← loadCounters).find? (·.1 == a.idHex) |>.map (·.2) |>.getD 0
    let counters := (← loadCounters).filter (·.1 != a.idHex) ++
      [(a.idHex, max stored a.signCount.toNat)]
    Store.writeSecret (← countersFile) (Bytes.ofString (Json.render
      (.obj (counters.map fun (k, n) => (k, .num (toString n))))))

/-- Add an approver, under the lock.  A credential id already registered is refused. -/
def addApprover (a : Approver) : IO (Except String Unit) :=
  lock.atomically do
    let as ← loadApprovers
    if as.any (·.credentialId == a.credentialId) then
      return .error "this key is already registered"
    saveApprovers (as ++ [a])
    return .ok ()

/-- Remove approvers by name or by credential id (hex, or a prefix of it at least eight long).
Returns those removed. -/
def removeApprovers (which : String) : IO (List Approver) :=
  lock.atomically do
    let as ← loadApprovers
    let hit (a : Approver) := a.name == which ||
      (which.length ≥ 8 && a.idHex.startsWith which)
    saveApprovers (as.filter (!hit ·))
    return as.filter hit

/-! ## Enrolment

A key is registered through a page served by kleisd, which needs a code that only the operator
can make: `kleis approver enrol --name …` writes one, by its hash, with an expiry, and prints
the link.  The code is the registration's challenge (`enrolChallenge`), so the page's
registration is bound to it, and it is consumed by the first registration that names it. -/

/-- The file of an enrolment code. -/
def enrolFileOf (code : String) : IO System.FilePath := do
  return (← enrolDir) / s!"{Bytes.toHex (Sha256.hash (Bytes.ofString code))}.json"

/-- Make an enrolment code for a key to be called `name`, valid for `ttl` seconds. -/
def createEnrolment (name : String) (ttl : Nat) : IO String := do
  let code ← Store.randomId 24
  let now ← Store.now
  Store.writeSecret (← enrolFileOf code) (Bytes.ofString (Json.render (.obj
    [("name", .str name), ("expires", .num (toString (now + ttl)))])))
  return code

/-- The name an enrolment code was made for, if it is pending and unexpired — without
consuming it. -/
def peekEnrolment (code : String) : IO (Except String String) := do
  if code.isEmpty || code.length > 128 then return .error "no such enrolment code"
  match ← Store.read? (← enrolFileOf code) with
  | none => return .error "no such enrolment code, or it was used"
  | some text =>
    match Json.parse text with
    | .error _ => return .error "the enrolment record does not read"
    | .ok j =>
      if ((j.int? "expires").getD 0).toNat ≤ (← Store.now) then
        return .error "the enrolment code has expired; make another"
      return .ok ((j.str? "name").getD "approver")

/-- Consume an enrolment code: the name it was made for, once. -/
def takeEnrolment (code : String) : IO (Except String String) :=
  lock.atomically do
    match ← peekEnrolment code with
    | .error e => return .error e
    | .ok name =>
      IO.FS.removeFile (← enrolFileOf code)
      return .ok name

end Approval
end Kleis
