import Kleis.Dirs
import Kleis.Util.Toml
import Std.Time

/-!
# Files on disk

Everything the daemon persists goes through here, for three reasons that are
all the same reason: a file holding a credential must never be readable by
anybody else, must never be half-written, and must never briefly exist with the
wrong permissions.

So a write creates the temporary file empty, restricts it, fills it, and only
then renames it over the target.  A reader either sees the old contents or the
new ones, and at no point does a world-readable file contain a secret.
-/

namespace Kleis
namespace Store

open LeanBiscuit (Bytes)

/-- Set the process's file mode creation mask, returning the one it replaces. -/
@[extern "kleis_set_umask"]
opaque setUmask (mask : UInt32) : IO UInt32

/-- Restrict a path to its owner. -/
def restrict (p : System.FilePath) (mode : String := "600") : IO Unit := do
  let _ ← IO.Process.run { cmd := "chmod", args := #[mode, p.toString] }

/-- Create a directory and everything above it, owner-only.

A directory that already exists is left as it is: one the operator made — a
mount, a setgid directory shared with another account — has the permissions
they chose, and changing them is not this function's call, nor always possible
for the account kleis runs as. -/
def mkdir (p : System.FilePath) : IO Unit := do
  if ← p.isDir then return
  IO.FS.createDirAll p
  restrict p "700"

/-- Write `contents` to a fresh temporary file beside `p`, with `mode` from the
start, and rename it into place.

The temporary name is random and the file is created exclusively, so nothing
already at that path — a symlink planted by whoever else can write to the
directory — is followed, truncated or chmodded on the way. -/
private def writeAtomically (p : System.FilePath) (contents : Bytes) (mode : String) :
    IO Unit := do
  let suffix ← IO.FS.withFile "/dev/urandom" .read fun h => h.read 8
  let tmp := System.FilePath.mk s!"{p.toString}.tmp.{Bytes.toHex suffix}"
  let h ← IO.FS.Handle.mk tmp .writeNew
  restrict tmp mode
  h.write contents
  h.flush
  IO.FS.rename tmp p

/-- Write a file atomically, owner-only.

The order matters: the temporary file is created empty, restricted, and only
then written, so a secret is never present in a file that anybody else could
still open. -/
def writeSecret (p : System.FilePath) (contents : Bytes) : IO Unit := do
  if let some parent := p.parent then mkdir parent
  writeAtomically p contents "600"

/-- Write a file atomically with the given mode, which it has from the moment it
is created: for a secret meant to be shared with one other account through a
group, which `writeSecret`'s owner-only mode would keep from it. -/
def writeWithMode (p : System.FilePath) (contents : Bytes) (mode : String) : IO Unit :=
  writeAtomically p contents mode

/-- Write a file atomically, without restricting it: for things that are not
secret and that other tools may want to read, such as the CA certificate. -/
def writePublic (p : System.FilePath) (contents : String) : IO Unit := do
  if let some parent := p.parent then IO.FS.createDirAll parent
  let tmp := System.FilePath.mk (p.toString ++ ".tmp")
  IO.FS.writeFile tmp contents
  -- Readable by everyone whatever the umask: the daemon runs under 077 (`kleisd`).
  restrict tmp "644"
  IO.FS.rename tmp p

/-- Read a file, or `none` if it is not there. -/
def read? (p : System.FilePath) : IO (Option String) := do
  if ← p.pathExists then pure (some (← IO.FS.readFile p)) else pure none

/-- Read a file as bytes, or `none`. -/
def readBin? (p : System.FilePath) : IO (Option Bytes) := do
  if ← p.pathExists then pure (some (← IO.FS.readBinFile p)) else pure none

/-- The last line of a file that is not blank, or `none` if it has none or does not exist.

The file is read in chunks of `chunk` bytes, and only the line being read and the last one
that was not blank are kept, so the memory this takes does not grow with the file.  A final
line without its newline counts. -/
def lastLine? (p : System.FilePath) (chunk : USize := 1048576) : IO (Option String) := do
  if !(← p.pathExists) then return none
  let blank (b : ByteArray) : Bool :=
    (b.findIdx? fun c => !(c == 32 || (9 ≤ c && c ≤ 13))).isNone
  let h ← IO.FS.Handle.mk p .read
  let mut last := ByteArray.empty
  let mut line := ByteArray.empty
  repeat
    let bytes ← h.read chunk
    if bytes.isEmpty then break
    let mut start := 0
    for i in [0:bytes.size] do
      if bytes.get! i == 10 then
        line := bytes.copySlice start line line.size (i - start)
        if !blank line then last := line
        line := ByteArray.empty
        start := i + 1
    line := bytes.copySlice start line line.size (bytes.size - start)
  if !blank line then last := line
  if last.isEmpty then return none
  match String.fromUTF8? last with
  | some text => return some text
  | none => throw <| IO.userError s!"{p}: the last line is not UTF-8"

/-- Append a line, creating the file if need be. -/
def appendLine (p : System.FilePath) (line : String) : IO Unit := do
  if let some parent := p.parent then mkdir parent
  let existed ← p.pathExists
  let h ← IO.FS.Handle.mk p .append
  h.putStr (line ++ "\n")
  h.flush
  if !existed then restrict p

/-- Every regular file in a directory with the given extension, sorted. -/
def listFiles (dir : System.FilePath) (ext : String) : IO (Array System.FilePath) := do
  if !(← dir.pathExists) then return #[]
  let entries ← dir.readDir
  let matching := entries.filterMap fun e =>
    if e.fileName.endsWith ("." ++ ext) then some e.path else none
  return matching.qsort fun a b => a.toString < b.toString

/-- Read `n` bytes from the system entropy source. -/
def randomBytes (n : Nat) : IO Bytes := do
  IO.FS.withFile "/dev/urandom" .read fun h => h.read n.toUSize

/-- A hex-encoded random identifier. -/
def randomId (bytes : Nat := 12) : IO String := do
  return Bytes.toHex (← randomBytes bytes)

/-- Seconds since the Unix epoch.

The wall clock rather than a monotonic counter: a policy's `time` fact decides
whether a token has expired, and a counter that restarted with the daemon would
let an expired token come back to life. -/
def now : IO Nat := do
  let t ← Std.Time.Timestamp.now
  let s := t.toSecondsSinceUnixEpoch.toInt
  return if s < 0 then 0 else s.toNat

end Store
end Kleis
