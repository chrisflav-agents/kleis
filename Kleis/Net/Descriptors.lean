/-!
# Open descriptors

How many files and sockets the process holds, against how many it may.  Every
connection the proxy serves holds at least two — the client's and the origin's — and
a daemon that runs out cannot accept another, so the count is watched rather than
discovered when everything stalls.
-/

namespace Kleis
namespace Net

/-- Raise the soft limit on open descriptors to the hard one, as far as the kernel
allows, and return the soft limit in force afterwards: 0 if it is unlimited or unknown. -/
@[extern "kleis_raise_nofile_limit"]
opaque raiseOpenFileLimit : IO UInt64

/-- How many descriptors this process has open, where the system says (`/proc/self/fd`,
on Linux); `none` elsewhere. -/
def openDescriptors : IO (Option Nat) := do
  try
    -- The listing itself holds one while it is read.
    return some ((← System.FilePath.readDir "/proc/self/fd").size - 1)
  catch _ => return none

/-- Whether `used` of `limit` descriptors is past `percent` per cent of it. -/
def pastShare (used limit percent : Nat) : Bool :=
  limit > 0 && used * 100 ≥ limit * percent

end Net
end Kleis
