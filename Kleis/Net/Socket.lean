import Kleis.Net.Resolve
import Kleis.Net.Stream
import Std.Internal.UV.TCP
import Std.Internal.UV.Timer
import Std.Sync.Mutex

/-!
# TCP

A `Stream` over a TCP connection, and the listener that produces them.

Connecting tries every address a name resolved to before giving up, which is
what makes the proxy work on a host whose IPv6 route is broken — the case that
otherwise shows up as an inexplicable hang on the first request.
-/

namespace Kleis
namespace Net
namespace Tcp

open LeanBiscuit (Bytes)
open Std.Net
open Std.Internal.UV.TCP

/-- Wait for a promised result, re-raising whatever it holds. -/
private def await (p : IO.Promise (Except IO.Error α)) : IO α := do
  match ← IO.wait p.result! with
  | .error e => throw e
  | .ok v => pure v

/-- Wrap an open socket as a stream.

With `idleSeconds` positive, a stream on which nothing has been read or written for that
long is closed, which ends a read blocked on it.  A peer that goes silent — a client killed
mid-request, a tunnel whose two ends both wait for the other, an origin that stopped
answering — would otherwise keep the task serving it, its thread, both descriptors and
whatever it had buffered for as long as the daemon runs.

Closing shuts the connection down gracefully, so that what was written goes out ahead of the
end of the stream, but waits at most `closeGraceSeconds` for that: a shutdown waits behind a
send still pending, and a peer that stopped reading without going away would otherwise keep
the descriptor, and the writer blocked on it, until it read again.  Once the deadline passes
the socket is closed anyway, and a write still pending fails.  With `closeGraceSeconds` zero,
and always when the idle timer closes the stream, the socket is closed at once. -/
def ofSocket (sock : Socket) (describe : String) (idleSeconds : Nat := 0)
    (closeGraceSeconds : Nat := 5) : IO Stream := do
  let closed ← IO.mkRef false
  -- Resolved by `close`.  A read waits on it as well as on the socket, so closing the
  -- stream wakes a read blocked in another task: neither `shutdown` nor `cancelRecv`
  -- does, and a tunnel whose origin never closed its side used to keep that task, its
  -- thread and both descriptors for good.
  let closedSignal ← IO.Promise.new (α := Unit)
  -- One task waiting on the signal for the stream's whole life, rather than one more per
  -- read: a task mapped over a promise nobody has resolved stays attached to it, so a new
  -- one on every read piled up until the stream closed — tens of thousands on a
  -- connection that relayed a large pack.
  let closedTask : Task (Option (Except IO.Error (Option ByteArray))) :=
    closedSignal.result?.map (fun _ => none)
  -- Whether the idle timer closed the stream, rather than somebody calling `close`.
  let idled ← IO.mkRef false
  let idleMessage := s!"{describe}: closed after {idleSeconds} s without a byte read or \
    written ([limits] idle_timeout_seconds)"
  -- After an idle close a read or write fails with the reason, so that whatever was
  -- relaying the stream records it, instead of a read ending as if the peer had closed.
  let ended : IO Bytes := do
    if ← idled.get then throw (IO.userError idleMessage) else return ByteArray.empty
  let timer ← if idleSeconds == 0 then pure none
    else some <$> Std.Internal.UV.Timer.mk (UInt64.ofNat (idleSeconds * 1000)) false
  -- Held while a read checks the flag and starts a receive, and while `close` cancels it:
  -- `close` either comes first and no receive is started on a socket being closed, or
  -- comes after and finds the receive to cancel.
  let lock ← Std.BaseMutex.new
  let exclusive : ∀ {α : Type}, IO α → IO α := fun act => do
    lock.lock
    try act finally lock.unlock
  -- Closing the socket gives its descriptor back now, rather than when the last reference
  -- to it goes: a task still holding the stream — a tunnel's other half, a closure the
  -- runtime keeps — no longer keeps the descriptor with it.
  let release : IO Unit := try sock.close catch _ => pure ()
  -- `graceful` false skips the shutdown: the idle timer closes a stream nothing has moved on
  -- for its whole timeout, a send still pending on it included, so nothing is left to flush.
  let closeWith (graceful : Bool) : IO Unit := do
    -- Taken and set at once: the owner and the idle timer may close the stream together,
    -- and only one of them may ask for the shutdown, which the runtime refuses twice.
    if ← closed.modifyGet fun c => (c, true) then return
    closedSignal.resolve ()
    -- Stopping the timer drops its promise, and with it the task below holding this
    -- closure, so a stream closed in time keeps nothing alive.
    if let some t := timer then t.stop
    let shutdown? ← exclusive do
      -- A receive still pending holds the socket until the peer sends or closes, which a
      -- peer that has gone away never does.
      try sock.cancelRecv catch _ => pure ()
      if !graceful || closeGraceSeconds == 0 then return none
      -- Refused at once on a socket whose receive or send failed (a peer that reset the
      -- connection): libuv no longer counts it as writable.
      try some <$> sock.shutdown catch _ => pure none
    match shutdown? with
    | none => release
    | some done =>
      -- The socket is closed once the shutdown is done, so that what was sent goes out
      -- ahead of the end of the stream.  Not waited for here: a shutdown waits behind a send
      -- still pending, and a peer that stopped reading without going away would keep
      -- whoever closed the stream — the task serving a connection, and its slot — waiting
      -- with it.  Closing never waits, so this may run on libuv's own loop.
      --
      -- Nor for longer than the deadline: past it the socket is closed with the send still
      -- pending, which fails it and wakes the writer, and gives the descriptor back.  Closing
      -- a closed socket does nothing, so whichever of the two comes second is harmless.
      let deadline ← try
          some <$> Std.Internal.UV.Timer.mk (UInt64.ofNat (closeGraceSeconds * 1000)) false
        catch _ => pure none
      match deadline with
      | none => release
      | some d =>
        let expired ← d.next
        let _ ← IO.mapTask (t := expired.result?) fun r => do
          if r.isSome then release
        -- Stopping the deadline drops its promise, and the task above with it.
        let _ ← IO.mapTask (t := done.result?) fun _ => do
          release
          d.stop
  let close : IO Unit := closeWith true
  if let some t := timer then
    let fired ← t.next
    -- As in `Proxy.readHead`: the callback may run on libuv's own loop, where closing —
    -- which waits for a socket operation — would wait for itself.
    let _ ← IO.mapTask (t := fired.result?) fun r => do
      if r.isSome then
        let _ ← IO.asTask (prio := .dedicated) do
          -- Said, so that an idle close is not taken for the peer hanging up: a quiet
          -- event stream or a slow answer cut off here is otherwise a mystery.
          if !(← closed.get) then
            idled.set true
            try
              let h ← IO.getStderr
              h.putStrLn s!"kleis: {idleMessage}"
              h.flush
            catch _ => pure ()
          closeWith false
  -- Activity puts the deadline off again.
  let touch : IO Unit := do
    if let some t := timer then t.reset
  return {
    read := fun max => do
      -- Under the lock, so that `close` either comes first and no receive is started, or
      -- comes after and cancels this one.  `close` sets the flag before it takes the lock.
      let started ← exclusive do
        if ← closed.get then return none
        return some (← sock.recv? (UInt64.ofNat (max.max 1))).result?
      let some receivedTask := started | ended
      -- `result?`, not `result!`: a receive `close` cancelled is dropped, not resolved.
      let first ← IO.waitAny [receivedTask.map fun r => some (r.getD (Except.ok none)), closedTask]
      match first with
      | none => ended
      | some (.error e) => throw e
      | some (.ok none) => ended
      | some (.ok (some b)) => touch; return b
    write := fun b => do
      if b.size == 0 then pure () else
        if ← idled.get then throw (IO.userError idleMessage)
        -- A send the idle timer's close cancelled fails with the reason, not as cancelled.
        try await (← sock.send #[b])
        catch e => if ← idled.get then throw (IO.userError idleMessage) else throw e
        touch
    close
    describe
  }

/-- Connect to a host and port, trying each resolved address in turn.

The error carries the last failure rather than the first: on a dual-stack host
the first attempt is usually the one that was never going to work, and
reporting it hides the reason the connection actually failed. -/
def connect (host : String) (port : UInt16) (idleSeconds : Nat := 0)
    (closeGraceSeconds : Nat := 5) : IO Stream := do
  let addrs ← resolve host port
  let mut lastError : Option IO.Error := none
  for addr in addrs do
    let sock ← Socket.new
    try
      await (← sock.connect addr)
      return ← ofSocket sock s!"tcp {host}:{port}" idleSeconds closeGraceSeconds
    catch e =>
      -- Its descriptor back now, not when the runtime lets go of the socket.
      try sock.close catch _ => pure ()
      lastError := some e
  match lastError with
  | some e => throw e
  | none => throw (IO.userError s!"`{host}` resolved to no usable address")

/-- Whether an IPv4 address, by its octets, is internal; see `isInternal`. -/
def isInternalV4 (b0 b1 b2 : Nat) : Bool :=
    b0 == 0 || b0 == 10 || b0 == 127 || (b0 == 169 && b1 == 254)
      || (b0 == 172 && 16 ≤ b1 && b1 ≤ 31) || (b0 == 192 && b1 == 168)
      || (b0 == 100 && 64 ≤ b1 && b1 ≤ 127)
      -- 192.0.0.0/24, IETF protocol assignments; 198.18.0.0/15, benchmarking
      || (b0 == 192 && b1 == 0 && b2 == 0) || (b0 == 198 && (b1 == 18 || b1 == 19))
      -- 192.0.2.0/24, 198.51.100.0/24, 203.0.113.0/24: documentation (TEST-NET-1 to -3)
      || (b0 == 192 && b1 == 0 && b2 == 2) || (b0 == 198 && b1 == 51 && b2 == 100)
      || (b0 == 203 && b1 == 0 && b2 == 113)
      || b0 ≥ 224

/-- Is an address one only this host or its own network should reach — loopback,
private, link-local, carrier-grade NAT, benchmarking, protocol assignments, documentation,
unspecified, multicast, unique-local, or an address that carries an IPv4 address and so may
lead to one of those: IPv4-mapped and -compatible, SIIT (`::ffff:0:a.b.c.d`), NAT64
(`64:ff9b::/96`, `64:ff9b:1::/48`), Teredo (`2001::/32`) and 6to4 (`2002::/16`), all but the
first two internal whatever they carry, since where they lead is up to a translator or relay?
What a blind tunnel must not be let at by default: the daemon's own host, a cloud
metadata service, the deployment's internal network. -/
def isInternal : Std.Net.SocketAddress → Bool
  | .v4 a => isInternalV4 a.addr.octets[0].toNat a.addr.octets[1].toNat a.addr.octets[2].toNat
  | .v6 a =>
    let s := a.addr.segments
    let first := s[0].toNat
    let allZeroUpTo (n : Nat) := (List.range n).all fun i => (s[i]?.map (·.toNat)).getD 0 == 0
    let embedded := isInternalV4 (s[6].toNat / 256) (s[6].toNat % 256) (s[7].toNat / 256)
    -- ::, ::1
    (allZeroUpTo 7 && s[7].toNat ≤ 1)
      -- fc00::/7, fe80::/10, ff00::/8
      || (first &&& 0xfe00) == 0xfc00 || (first &&& 0xffc0) == 0xfe80 || (first &&& 0xff00) == 0xff00
      -- ::ffff:a.b.c.d and ::a.b.c.d, judged as the IPv4 address they are
      || (allZeroUpTo 5 && (s[5].toNat == 0xffff || s[5].toNat == 0) && embedded)
      -- ::ffff:0:a.b.c.d (SIIT, RFC 7915)
      || (allZeroUpTo 4 && s[4].toNat == 0xffff && s[5].toNat == 0)
      -- 64:ff9b::/96, 64:ff9b:1::/48 (RFC 8215), 2002::/16
      || (first == 0x64 && s[1].toNat == 0xff9b && (List.range 4).all (fun i => s[i + 2]!.toNat == 0))
      || (first == 0x64 && s[1].toNat == 0xff9b && s[2].toNat == 1)
      || first == 0x2002
      -- 2001::/32 (Teredo), 2001:db8::/32 (documentation)
      || (first == 0x2001 && (s[1].toNat == 0 || s[1].toNat == 0xdb8))

/-- Connect to a host, but only to the addresses `allow` accepts.

The check and the connection are on the same resolved addresses: resolving once
to check and letting `connect` resolve again would let a name that answers
differently the second time — DNS rebinding — through the check. -/
def connectChecked (host : String) (port : UInt16) (allow : Std.Net.SocketAddress → Bool)
    (idleSeconds : Nat := 0) (closeGraceSeconds : Nat := 5) : IO Stream := do
  let addrs ← resolve host port
  let allowed := addrs.filter allow
  if allowed.isEmpty && !addrs.isEmpty then
    throw (IO.userError s!"`{host}` resolves only to addresses this proxy does not tunnel to")
  let mut lastError : Option IO.Error := none
  for addr in allowed do
    let sock ← Socket.new
    try
      await (← sock.connect addr)
      return ← ofSocket sock s!"tcp {host}:{port}" idleSeconds closeGraceSeconds
    catch e =>
      -- Its descriptor back now, not when the runtime lets go of the socket.
      try sock.close catch _ => pure ()
      lastError := some e
  match lastError with
  | some e => throw e
  | none => throw (IO.userError s!"`{host}` resolved to no usable address")

/-- Bind and listen. -/
def listen (host : String) (port : UInt16) (backlog : Nat := 128) : IO (Socket × UInt16) := do
  let addrs ← resolve host port
  let addr := addrs[0]!
  let sock ← Socket.new
  sock.bind addr
  sock.listen (UInt32.ofNat backlog)
  let bound ← sock.getSockName
  let actual := match bound with
    | .v4 a => a.port
    | .v6 a => a.port
  return (sock, actual)

/-- Accept one connection. -/
def accept (server : Socket) (idleSeconds : Nat := 0) (closeGraceSeconds : Nat := 5) :
    IO Stream := do
  let client ← await (← server.accept)
  let peer ← try
      let a ← client.getPeerName
      pure (match a with
        | .v4 x => toString x.addr
        | .v6 x => toString x.addr)
    catch _ => pure "unknown"
  ofSocket client peer idleSeconds closeGraceSeconds

/-- The peer's address, for the `client_ip` fact. -/
def peerAddress (sock : Socket) : IO String := do
  try
    match ← sock.getPeerName with
    | .v4 a => return toString a.addr
    | .v6 a => return toString a.addr
  catch _ => return "unknown"

end Tcp
end Net
end Kleis
