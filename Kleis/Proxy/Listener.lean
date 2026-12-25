import Kleis.Proxy.Session
import Kleis.Net.Descriptors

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

/-- How long the accept loop waits before trying again after an accept failed, in
milliseconds: twice the last wait, from 100 ms up to 5 s.  An accept that keeps failing —
the daemon out of descriptors, say — is then tried a few times a second at first and
every few seconds after, not ten times a second for as long as it lasts. -/
def acceptRetryDelay (last : Nat) : Nat :=
  if last == 0 then 100 else min (2 * last) 5000

/-- Whether an accept failure is to be logged: the first of a run of failures, and after
that at most one a minute, which says how many there were since.  `lastLogged` is when the
last one was, `none` before the first. -/
def logAcceptFailure (now : Nat) (lastLogged : Option Nat) : Bool :=
  match lastLogged with
  | none => true
  | some t => now ≥ t + 60000

/-- Accept connections until the process ends.

A `repeat` because it genuinely does not terminate: a daemon's accept loop has
no measure that decreases.  This is the boundary the design draws — everything
from `Kleis.Model` through `Kleis.Policy` is total, and the loops that are not
are the ones whose whole purpose is to run forever. -/
def acceptLoop (ctx : Context) (slots : Slots)
    (server : Std.Internal.UV.TCP.Socket) : IO Unit := do
  -- Since the last connection accepted: the last wait after a failed accept, how many
  -- failures were not logged, and when one last was.
  let mut delay := 0
  let mut failures := 0
  let mut lastLogged : Option Nat := none
  repeat
    -- An accept that fails — out of descriptors, most likely — is said and tried again a
    -- moment later, rather than ending the loop: the daemon would otherwise go on running
    -- without ever accepting another connection, long after the descriptors came back.
    let accepted : Except IO.Error Net.Stream ←
      try
        Except.ok <$> Net.Tcp.accept server ctx.config.idleTimeoutSeconds
          ctx.config.closeGraceSeconds
      catch e => pure (Except.error e)
    let client ← match accepted with
      | .ok client => pure client
      | .error e =>
        let now ← IO.monoMsNow
        delay := acceptRetryDelay delay
        if logAcceptFailure now lastLogged then
          let since := if failures == 0 then "" else s!" ({failures} more since the last said)"
          try log s!"kleis: accepting a connection failed: {e}{since}; trying again in {delay} ms"
          catch _ => pure ()
          failures := 0
          lastLogged := some now
        else
          failures := failures + 1
        IO.sleep (UInt32.ofNat delay)
        continue
    if lastLogged.isSome then
      let since := if failures == 0 then "" else s!" ({failures} more failures since the last said)"
      try log s!"kleis: accepting connections again{since}" catch _ => pure ()
    delay := 0
    failures := 0
    lastLogged := none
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

/-- Watch the open descriptors against the limit, every `intervalMs`, and warn once each
time they pass 80 % of it: a daemon that runs out cannot accept another connection, and
clients see only resets and empty replies.  Quiet again once they are back under 70 %. -/
partial def watchDescriptors (limit : Nat) (intervalMs : UInt32 := 10000)
    (warned : Bool := false) : IO Unit := do
  IO.sleep intervalMs
  let warned ← match ← Net.openDescriptors with
    | none => return
    | some used =>
      if !warned && Net.pastShare used limit 80 then
        try log s!"kleis: warning: {used} of {limit} open files in use; raise LimitNOFILE \
          (systemd) or `ulimit -n`, or lower [limits] max_connections"
        catch _ => pure ()
        pure true
      else pure (warned && Net.pastShare used limit 70)
  watchDescriptors limit intervalMs warned

/-- Serve until the process ends. -/
def serve (ctx : Context) : IO Unit := do
  let limit := (← Net.raiseOpenFileLimit).toNat
  let (server, port) ← Net.Tcp.listen ctx.config.listenHost ctx.config.listenPort
  log s!"kleis: listening on {ctx.config.listenHost}:{port}"
  if limit > 0 then
    -- A connection being served holds two descriptors, a client's and an origin's.
    if 2 * ctx.config.maxConnections + 64 > limit then
      log s!"kleis: warning: {limit} open files allowed, fewer than {ctx.config.maxConnections} \
        connections ([limits] max_connections) may need; raise LimitNOFILE or lower it"
    let _ ← IO.asTask (prio := .dedicated) (watchDescriptors limit)
  let _ ← IO.asTask (prio := .dedicated) (ctx.watch log (onRevocations := do
    voidDeadApprovals ctx (← Approval.listMeta) (← Store.now)))
  let registry ← ctx.registry.get
  log s!"kleis: {registry.manifests.size} service(s), {registry.grants.size} grant(s)"
  for m in registry.manifests do
    log s!"kleis:   {m.name} → {String.intercalate ", " m.hosts}"
  acceptLoop ctx (← Slots.create ctx.config.maxConnections) server

end Proxy
end Kleis
