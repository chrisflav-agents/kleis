import Kleis.Proxy.Session

/-!
# The accept loop

Bind, accept, and hand each connection to a dedicated task.

A connection that fails takes nothing else with it: the handler catches
everything, because a malformed request from one client must not stop the
daemon serving the others.  What it does not do is swallow the reason — every
failure is logged with the address it came from.
-/

namespace Kleis
namespace Proxy

open LeanBiscuit

/-- Write a line to standard error, flushed, so that a daemon whose output is
piped somewhere still says what it is doing as it happens. -/
def log (message : String) : IO Unit := do
  let h ← IO.getStderr
  h.putStrLn message
  h.flush

/-- How many connections are being served, against how many may be. -/
structure Slots where
  /-- Connections being served. -/
  used : IO.Ref Nat
  /-- The most that may be. -/
  cap : Nat

/-- No connection served yet. -/
def Slots.create (cap : Nat) : IO Slots := do return { used := ← IO.mkRef 0, cap }

/-- Take a slot, if one is free. -/
def Slots.take (s : Slots) : IO Bool :=
  s.used.modifyGet fun n => if n < s.cap then (true, n + 1) else (false, n)

/-- Give a slot back. -/
def Slots.release (s : Slots) : IO Unit := s.used.modify (· - 1)

/-- Accept connections until the process ends.

`partial` because it genuinely does not terminate: a daemon's accept loop has
no measure that decreases.  This is the boundary the design draws — everything
from `Kleis.Model` through `Kleis.Policy` is total, and the loops that are not
are the ones whose whole purpose is to run forever. -/
partial def acceptLoop (ctx : Context) (slots : Slots)
    (server : Std.Internal.UV.TCP.Socket) : IO Unit := do
  let client ← Net.Tcp.accept server ctx.config.idleTimeoutSeconds
  let peer := client.describe
  if ← slots.take then
    -- The slot is given back however the task ends, a `log` that throws on a broken
    -- standard error included: one kept would never be free again.
    let serveOne : IO Unit := do
      try
        handleConnection ctx client peer
      catch e =>
        log s!"kleis: {peer}: {e}"
      try client.close catch _ => pure ()
    let _ ← IO.asTask (prio := .dedicated) do
      try serveOne finally slots.release
  else
    -- Answered on a task of its own, so that a client that does not read cannot stall
    -- the accept loop; the idle timeout ends it if it never does.
    let _ ← IO.asTask do
      try
        client.write (Http.simpleResponse 503 "text/plain" "too many connections\n")
      catch _ => pure ()
      try client.close catch _ => pure ()
    log s!"kleis: {peer}: refused, {slots.cap} connections are already being served"
  acceptLoop ctx slots server

/-- Serve until the process ends. -/
def serve (ctx : Context) : IO Unit := do
  let (server, port) ← Net.Tcp.listen ctx.config.listenHost ctx.config.listenPort
  log s!"kleis: listening on {ctx.config.listenHost}:{port}"
  let _ ← IO.asTask (prio := .dedicated) (ctx.watch log (onRevocations := do
    voidDeadApprovals ctx (← Approval.listMeta) (← Store.now)))
  let registry ← ctx.registry.get
  log s!"kleis: {registry.manifests.size} service(s), {registry.grants.size} grant(s)"
  for m in registry.manifests do
    log s!"kleis:   {m.name} → {String.intercalate ", " m.hosts}"
  acceptLoop ctx (← Slots.create ctx.config.maxConnections) server

end Proxy
end Kleis
