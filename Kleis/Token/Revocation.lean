import Kleis.Token.Issue
import Std.Data.HashSet
import Std.Sync.Mutex

/-!
# Revocation

A biscuit carries one revocation identifier per block, and every identifier of
every block is checked.  So revoking a token also revokes every attenuation
anybody has ever derived from it — which is the behaviour a lost laptop calls
for, and the reason the list is keyed on identifiers rather than on tokens.

The list is a file of hex identifiers, one per line, read fresh whenever the
daemon is asked to reload.  Small enough to keep in memory, append-only in
practice, and readable by a person deciding whether a revocation took.
-/

namespace Kleis
namespace Token

open LeanBiscuit

/-- The revocation list, in memory. -/
structure Revocations where
  /-- The revoked identifiers, hex. -/
  ids : List String
  /-- The identifiers revoked as compromised (`revokeCompromised`), each with the reason given.
  Every one of them is revoked as well; being listed here also withdraws the requests the token
  held for approval, which an ordinary revocation leaves to the token's identity. -/
  compromised : List (String × String) := []
  deriving Inhabited

/-- What was just read from disk, and whatever is in memory that it lacks: a revocation
made a moment ago is in memory and on disk, but a read of the file that raced its write
would drop it.

The list only grows — every job's token is revoked when the job ends — so the union is
taken through a set: compared pairwise it cost the square of the list's length on every
reload, and reloads come every few seconds while jobs end. -/
def Revocations.merge (disk inMemory : Revocations) : Revocations :=
  let known : Std.HashSet String := disk.ids.foldl (·.insert ·) {}
  let knownCompromised : Std.HashSet String := disk.compromised.foldl (·.insert ·.1) {}
  { ids := disk.ids ++ inMemory.ids.filter (!known.contains ·)
    compromised := disk.compromised ++
      inMemory.compromised.filter (!knownCompromised.contains ·.1) }

/-- The reason a token was revoked as compromised, if it was: the one given with the first of
`ids` found listed. -/
def Revocations.compromisedWhy? (r : Revocations) (ids : List String) : Option String :=
  (r.compromised.find? fun (id, _) => ids.contains id).map (·.2)

/-- The lines of a list file that say something: neither blank nor a `#` comment. -/
private def listLines (text : String) : List String :=
  ((text.splitOn "\n").map Str.trim).filter fun l => !l.isEmpty && !l.startsWith "#"

/-- The reason kept when none was given. -/
def defaultCompromiseReason : String := "revoked as compromised"

/-- The longest a joined reason is kept. -/
def maxJoinedReason : Nat := 1000

/-- The reasons one revocation was given, as one: in the order given, each once, joined with
`; `.  The placeholder (`defaultCompromiseReason`) is no reason, and is dropped when a real one
is given.  At most `maxJoinedReason` characters. -/
private def joinReasons (reasons : Array String) : String :=
  let real := reasons.filter (· != defaultCompromiseReason)
  let kept := (if real.isEmpty then reasons else real).foldl (init := #[]) fun acc r =>
    if r.isEmpty || acc.contains r then acc else acc.push r
  String.ofList (("; ".intercalate kept.toList).toList.take maxJoinedReason)

/-- The lines of the compromised list, as `(id, reason)`: `<id>\t<reason>`, one per line; an id
with no reason was revoked as compromised all the same. -/
private def compromisedLines : IO (Array (String × String)) := do
  match ← Store.read? (← Dirs.compromised) with
  | none => return #[]
  | some text =>
    return (listLines text).toArray.map fun l =>
      match l.splitOn "\t" with
      | id :: rest => (Str.trim id, Str.trim ("\t".intercalate rest))
      | [] => (l, "")

/-- Read the revocation list. -/
def loadRevocations : IO Revocations := do
  let ids := match ← Store.read? (← Dirs.revocations) with
    | none => []
    | some text => listLines text
  -- An id listed on several lines (revoked as compromised again, with another reason) is one
  -- entry, its reasons joined in the order they were given.
  let (order, reasons) := (← compromisedLines).foldl
    (init := (#[], ({} : Std.HashMap String (Array String)))) fun (order, m) (id, why) =>
      match m[id]? with
      | some rs => (order, m.insert id (rs.push why))
      | none => (order.push id, m.insert id #[why])
  let compromised := order.toList.map fun id => (id, joinReasons (reasons.getD id #[]))
  return { ids, compromised }

/-- Revoke every identifier of a token, by its recorded identifiers. -/
def revoke (ids : List String) : IO Unit := do
  let path ← Dirs.revocations
  let existing ← loadRevocations
  for id in ids do
    if !existing.ids.contains id then
      Store.appendLine path id

/-- A reason as it is kept: on one line, without control characters, at most 200 characters,
and `revoked as compromised` if none was given. -/
def compromiseReason (reason : String) : String :=
  let r := Str.trim (String.map (fun c => if c.toNat < 32 || c.toNat == 127 then ' ' else c) reason)
  if r.isEmpty then defaultCompromiseReason else String.ofList (r.toList.take 200)

/-- Revoke a token as compromised: revoke it (`revoke`), and list its identifiers, with the reason,
as compromised.  What the token held for approval is then withdrawn with the reason, even while
another token of its identity is valid — unlike a revocation for rotation, which leaves those
requests to the identity.  Listed as compromised before it is revoked, so that a daemon that sees
the revocation already knows it was for a compromise.  A token revoked before may be revoked as
compromised later.  Revoked as compromised again with another reason, the reason is added to the
ones already given (read back joined with `; `) rather than dropped; the same reason twice is
kept once. -/
def revokeCompromised (ids : List String) (reason : String) : IO Unit := do
  let path ← Dirs.compromised
  let lines ← compromisedLines
  let reason := compromiseReason reason
  for id in ids do
    -- Not written again if this reason was given already, or if none was given and it is listed.
    let listed := lines.filter (·.1 == id)
    if listed.isEmpty || (reason != defaultCompromiseReason && !listed.any (·.2 == reason)) then
      Store.appendLine path s!"{id}\t{reason}"
  revoke ids

/-- Whether a string is an identity as `identityOf?` writes it: 64 lowercase hexadecimal digits.
Checked before one is made into a path. -/
def validIdentity (i : String) : Bool :=
  i.length == 64 && i.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- The file listing the tokens issued under an identity, by their first revocation id, one per
line: so that finding whether an identity still has a valid token reads the records of that
identity's tokens and not every token ever issued. -/
def identityIndexOf (identity : String) : IO System.FilePath := do
  return (← Dirs.issued) / "identities" / identity

/-- The lock every rewrite of an identity's list (`recordIssued`) is made under, so that two
tokens of one identity issued at once by the daemon do not each drop the other. -/
initialize identityIndexLock : Std.Mutex Unit ← Std.Mutex.new ()

/-- The identifiers an identity's list names, in order. -/
private def indexLines (text : String) : List String :=
  ((text.splitOn "\n").map Str.trim).filter (!·.isEmpty)

/-- An issued record by the revocation id it is filed under — its first — from its own file
alone, without `findIssuedExactly?`'s scan of every record when there is none. -/
def recordFiledUnder? (id : String) : IO (Option IssuedRecord) := do
  if id.isEmpty || !id.all Char.isHexDigit then return none
  let some rt ← Store.read? ((← Dirs.issued) / s!"{id}.json") | return none
  return (Json.parse rt).toOption.bind (IssuedRecord.ofJson · |>.toOption)

/-- Record that a token was issued, so it can be listed and revoked later — and, if it has an
identity, under that identity.

The identity's list is written again without the tokens that can no longer be the identity's
valid one — past their expiry when this one was issued, revoked, or without a record — so that
it holds the tokens that may still be valid, and `liveRecordOf?` does not read one more record
for every rotation there ever was.  Under `identityIndexLock` in the daemon; a `kleis token issue`
of the same identity at the same moment could still drop the other's line, and the token it
names would then not be found as the identity's valid one: what it held would be withdrawn
early, never kept late. -/
def recordIssued (r : IssuedRecord) : IO Unit := do
  let dir ← Dirs.issued
  let name := (r.revocationIds.headD "unknown")
  Store.writeSecret (dir / s!"{name}.json") (Bytes.ofString (Json.render r.toJson))
  if let some i := r.identity then
    if validIdentity i && !r.revocationIds.isEmpty then
      identityIndexLock.atomically do
        let path ← identityIndexOf i
        let revoked : Std.HashSet String := (← loadRevocations).ids.foldl (·.insert ·) {}
        let listed := match ← Store.read? path with
          | some text => indexLines text
          | none => []
        let mut kept : Array String := #[]
        for id in listed do
          if id == name || kept.contains id then continue
          let some old ← recordFiledUnder? id | continue
          if old.identity != some i || old.expires ≤ r.issued then continue
          if old.revocationIds.any revoked.contains then continue
          kept := kept.push id
        kept := kept.push name
        Store.writeSecret path (Bytes.ofString (String.join (kept.toList.map (· ++ "\n"))))

/-- Every token that was issued and has not been forgotten. -/
def listIssued : IO (Array IssuedRecord) := do
  let files ← Store.listFiles (← Dirs.issued) "json"
  let mut out : Array IssuedRecord := #[]
  for f in files do
    if let some text ← Store.read? f then
      if let .ok j := Json.parse text then
        if let .ok r := IssuedRecord.ofJson j then
          out := out.push r
  return out

/-- Find an issued record by one of its revocation identifiers, exactly.

The record is filed under its first identifier, which is the one an issuer is
handed back first, so that one is a single file read rather than a scan of
every token ever issued; any other identifier falls back to the scan. -/
def findIssuedExactly? (id : String) : IO (Option IssuedRecord) := do
  if !id.isEmpty && id.all Char.isHexDigit then
    if let some text ← Store.read? ((← Dirs.issued) / s!"{id}.json") then
      if let .ok j := Json.parse text then
        if let .ok r := IssuedRecord.ofJson j then
          if r.revocationIds.contains id then return some r
  return (← listIssued).find? (·.revocationIds.contains id)

/-- A token of this identity that is valid now — issued by kleis, recorded with this identity,
not revoked and not past its expiry — the one that lasts longest if there are several.  `none`
if there is none: every token of the identity has been revoked or has expired, and whoever it
stood for holds no token any more.  A token issued before identities were recorded is not
found here.  The list holds the tokens that were not yet dead when the last one was issued
(`recordIssued`), so this reads a record for each token that may still be valid, not one for
every rotation. -/
def liveRecordOf? (identity : String) (revoked : List String) (now : Nat) :
    IO (Option IssuedRecord) := do
  if !validIdentity identity then return none
  let some text ← Store.read? (← identityIndexOf identity) | return none
  let revokedSet : Std.HashSet String := revoked.foldl (·.insert ·) {}
  let mut best : Option IssuedRecord := none
  for id in indexLines text do
    -- The record's own file, not `findIssuedExactly?`: that falls back to reading every record
    -- when a file is missing.
    let some r ← recordFiledUnder? id | continue
    if r.identity != some identity || r.expires ≤ now then continue
    if r.revocationIds.any revokedSet.contains then continue
    if best.all (·.expires < r.expires) then best := some r
  return best

/-- Find an issued record by any of its revocation identifiers, or by a prefix
of one — so that a person can revoke by the short form the CLI prints. -/
def findIssued? (records : Array IssuedRecord) (needle : String) :
    Option IssuedRecord :=
  Array.find? (fun r => r.revocationIds.any fun id => id.startsWith needle) records

end Token
end Kleis
