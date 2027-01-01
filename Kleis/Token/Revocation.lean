import Kleis.Token.Issue
import Std.Data.HashSet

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
  deriving Inhabited

/-- What was just read from disk, and whatever is in memory that it lacks: a revocation
made a moment ago is in memory and on disk, but a read of the file that raced its write
would drop it.

The list only grows — every job's token is revoked when the job ends — so the union is
taken through a set: compared pairwise it cost the square of the list's length on every
reload, and reloads come every few seconds while jobs end. -/
def Revocations.merge (disk inMemory : Revocations) : Revocations :=
  let known : Std.HashSet String := disk.ids.foldl (·.insert ·) {}
  { ids := disk.ids ++ inMemory.ids.filter (!known.contains ·) }

/-- Read the revocation list. -/
def loadRevocations : IO Revocations := do
  match ← Store.read? (← Dirs.revocations) with
  | none => return { ids := [] }
  | some text =>
    let ids := ((text.splitOn "\n").map Str.trim).filter fun l =>
      !l.isEmpty && !l.startsWith "#"
    return { ids }

/-- Revoke every identifier of a token, by its recorded identifiers. -/
def revoke (ids : List String) : IO Unit := do
  let path ← Dirs.revocations
  let existing ← loadRevocations
  for id in ids do
    if !existing.ids.contains id then
      Store.appendLine path id

/-- Whether a string is an identity as `identityOf?` writes it: 64 lowercase hexadecimal digits.
Checked before one is made into a path. -/
def validIdentity (i : String) : Bool :=
  i.length == 64 && i.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- The file listing the tokens issued under an identity, by their first revocation id, one per
line: so that finding whether an identity still has a valid token reads the records of that
identity's tokens and not every token ever issued. -/
def identityIndexOf (identity : String) : IO System.FilePath := do
  return (← Dirs.issued) / "identities" / identity

/-- Record that a token was issued, so it can be listed and revoked later — and, if it has an
identity, under that identity. -/
def recordIssued (r : IssuedRecord) : IO Unit := do
  let dir ← Dirs.issued
  let name := (r.revocationIds.headD "unknown")
  Store.writeSecret (dir / s!"{name}.json") (Bytes.ofString (Json.render r.toJson))
  if let some i := r.identity then
    if validIdentity i && !r.revocationIds.isEmpty then
      Store.appendLine (← identityIndexOf i) name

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
found here. -/
def liveRecordOf? (identity : String) (revoked : List String) (now : Nat) :
    IO (Option IssuedRecord) := do
  if !validIdentity identity then return none
  let some text ← Store.read? (← identityIndexOf identity) | return none
  let revokedSet : Std.HashSet String := revoked.foldl (·.insert ·) {}
  let mut best : Option IssuedRecord := none
  for id in ((text.splitOn "\n").map Str.trim).filter (!·.isEmpty) do
    -- The record's own file, not `findIssuedExactly?`: that falls back to reading every record
    -- when a file is missing.
    if !id.all Char.isHexDigit then continue
    let some rt ← Store.read? ((← Dirs.issued) / s!"{id}.json") | continue
    let some r := (Json.parse rt).toOption.bind (IssuedRecord.ofJson · |>.toOption) | continue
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
