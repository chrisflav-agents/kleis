import KleisTests.Harness

/-!
# What the daemon keeps, and for how long

Everything a long-running kleisd holds on to between requests is bounded, and every
connection ends once its peer goes silent.  Each of these was once unbounded, and a
daemon serving many agents for weeks grew past a gigabyte.
-/

namespace KleisTests

open Kleis LeanBiscuit

def boundsTests : IO Unit := do
  group "bounds on what the daemon keeps"

  -- Certificates: the name is the client's to choose.
  let root ← Ca.loadOrCreateRoot
  let cache ← Ca.Cache.create root (capacity := 2)
  let _ ← cache.contextFor "a.example"
  let _ ← cache.contextFor "b.example"
  -- Using `a` again makes `b` the least recently used.
  let _ ← cache.contextFor "A.example"
  let _ ← cache.contextFor "c.example"
  let names := (← cache.entries.get).map (·.1)
  checkEq "the context cache keeps at most its capacity" names.size 2
  check "and drops the least recently used" (names == #["a.example", "c.example"]) s!"{names}"

  -- Live credentials: as many keys as narrowings, so a cap as well as expiry.
  let live (expires : Option Nat) : Credential.Live :=
    { secret := Credential.Secret.ofString "s", expires }
  let mut es : Array (String × Credential.Live) := #[]
  for i in [0:Credential.entryCap + 10] do
    es := Credential.Cache.stored es s!"k{i}" (live (some 10000)) 100
  checkEq "the credential cache keeps at most its cap" es.size Credential.entryCap
  check "and drops the oldest" ((es[0]?.map (·.1)) == some "k10")
  let swept := Credential.Cache.stored #[("old", live (some 50)), ("same", live none)] "same"
    (live none) 100
  check "an expired credential goes when another is stored"
    (swept.map (·.1) == #["same"]) s!"{swept.map (·.1)}"

  -- Revocations: a union taken through a set, which keeps what only memory has.
  let disk : Token.Revocations := { ids := ["a", "b"] }
  let merged := disk.merge { ids := ["c", "a", "d"] }
  checkEq "a reload keeps the revocations only memory has" merged.ids ["a", "b", "c", "d"]
  let many : Token.Revocations := { ids := (List.range 20000).map toString }
  let t0 ← IO.monoMsNow
  let merged := many.merge { ids := (List.range 20000).map (toString <| · + 10000) }
  let took := (← IO.monoMsNow) - t0
  checkEq "the union of long lists is right" merged.ids.length 30000
  check "and is not quadratic in their length" (took < 2000) s!"{took} ms"

  -- Idle origin connections: put back sweeps the stale ones, not only take.
  let closedCount ← IO.mkRef 0
  let fake (name : String) : Net.Stream :=
    { read := fun _ => pure ByteArray.empty, write := fun _ => pure ()
      close := closedCount.modify (· + 1), describe := name }
  let pool ← Proxy.Pool.create 30
  pool.idle.set #[("x", fake "stale", 0)]
  pool.put "y" (fake "fresh")
  checkEq "putting a connection back closes the stale ones" (← closedCount.get) 1
  checkEq "and keeps only the fresh" ((← pool.idle.get).map (·.2.1.describe)) #["fresh"]

  group "connections end when their peer goes silent"
  let (server, port) ← Net.Tcp.listen "127.0.0.1" 0
  let accepted ← IO.asTask (prio := .dedicated) do
    let s ← Net.Tcp.accept server (idleSeconds := 1)
    let t0 ← IO.monoMsNow
    -- The client sends nothing: the read must end, not wait for ever.
    let got ← try (s.read 4096).map Except.ok catch e => pure (.error (toString e))
    let waited := (← IO.monoMsNow) - t0
    let again ← try (s.read 4096).map Except.ok catch e => pure (.error (toString e))
    return (got, again, waited)
  let client ← Net.Tcp.connect "127.0.0.1" port
  match ← IO.wait accepted with
  | .ok (got, again, waited) =>
    -- Failing with the reason, so that a relay records an idle close as one rather
    -- than as the peer having hung up.
    let (failed, said) := match got with
      | .error e => ((e.splitOn "idle_timeout_seconds").length != 1, e)
      | .ok b => (false, s!"it returned {b.size} bytes")
    check "a read on a silent connection fails with the reason" failed said
    check "after the idle timeout" (waited ≥ 500 && waited < 10000) s!"{waited} ms"
    check "and so does every read after it" (match again with | .error _ => true | _ => false)
  | .error e => check "the silent connection was closed" false (toString e)
  client.close

  -- A stream closed by its owner still reads as ended, not as failed.
  let (server, port) ← Net.Tcp.listen "127.0.0.1" 0
  let closing ← IO.asTask (prio := .dedicated) do
    let s ← Net.Tcp.accept server (idleSeconds := 30)
    s.close
    s.read 4096
  let client ← Net.Tcp.connect "127.0.0.1" port
  match ← IO.wait closing with
  | .ok b => checkEq "a read after close is the end of the stream" b.size 0
  | .error e => check "a read after close is the end of the stream" false (toString e)
  client.close

  -- Activity puts the deadline off: a slow but steady peer is not cut off.
  let (server, port) ← Net.Tcp.listen "127.0.0.1" 0
  let steady ← IO.asTask (prio := .dedicated) do
    let s ← Net.Tcp.accept server (idleSeconds := 1)
    let mut total := 0
    for _ in [0:10] do
      let got ← s.read 4096
      if got.size == 0 then break
      total := total + got.size
    s.close
    return total
  let client ← Net.Tcp.connect "127.0.0.1" port
  for _ in [0:4] do
    IO.sleep 600
    client.write (Bytes.ofString "tick")
  client.close
  match ← IO.wait steady with
  | .ok n => checkEq "a peer that keeps talking within the timeout is not cut off" n 16
  | .error e => check "the steady connection was served" false (toString e)

  group "large writes through TLS"
  -- Sliced: a write bigger than the slice arrives whole and in order.
  let cache ← Ca.Cache.create root
  let caFile := ((← Dirs.ca) / "ca.crt").toString
  Store.writePublic (System.FilePath.mk caFile) root.pem
  let (server, port) ← Net.Tcp.listen "127.0.0.1" 0
  let size := 3 * 1024 * 1024 + 17
  let payload := ByteArray.mk ((Array.range size).map fun i => UInt8.ofNat (i % 251))
  let sender ← IO.asTask (prio := .dedicated) do
    let raw ← Net.Tcp.accept server
    let (hello, sni) ← Proxy.peekSni raw
    let tls ← Net.tlsServer (← cache.contextFor (sni.getD "localhost")) raw hello
    tls.write payload
    tls.close
  let clientCtx ← Net.Tls.mkClientContext caFile
  let tls ← Net.tlsClient clientCtx (← Net.Tcp.connect "127.0.0.1" port) "big.example"
  let got ← tls.readExactly size
  tls.close
  let _ ← IO.wait sender
  checkEq "a large write arrives whole" got.size size
  check "and in order" (got == payload)
  -- A short write is retried with the same bytes in a new array; OpenSSL refuses that
  -- as a "bad write retry" unless the session was told to expect it.
  let session ← Net.Tls.mkSession clientCtx false "big.example"
  check "a session takes a retried write from a moved buffer"
    (← Net.Tls.acceptsMovingWrite session)

  group "an accept that keeps failing"
  checkEq "is tried again after 100 ms at first" (Proxy.acceptRetryDelay 0) 100
  checkEq "then after twice as long each time" (Proxy.acceptRetryDelay 400) 800
  checkEq "up to 5 s" (Proxy.acceptRetryDelay 3200) 5000
  checkEq "and no longer" (Proxy.acceptRetryDelay 5000) 5000
  check "its first failure is logged" (Proxy.logAcceptFailure 1000 none)
  check "the next ones within a minute are not" (!Proxy.logAcceptFailure 50000 (some 1000))
  check "one a minute later is" (Proxy.logAcceptFailure 61000 (some 1000))

  group "connections give their descriptors back"
  match ← Net.openDescriptors with
  | none => say "  (skipped: this system does not list a process's descriptors)"
  | some _ =>
    let (server, port) ← Net.Tcp.listen "127.0.0.1" 0
    -- Accept one connection and let go of it with the client's bytes unread, which makes
    -- the kernel reset the connection rather than close it.
    let acceptAndReset : IO (Task (Except IO.Error Unit)) := IO.asTask (prio := .dedicated) do
      let accepted ← IO.wait (← server.accept).result?
      match accepted with
      | some (.ok _) => IO.sleep 50
      | _ => pure ()
    let resetRound : IO Bool := do
      let peer ← acceptAndReset
      let client ← Net.Tcp.connect "127.0.0.1" port (idleSeconds := 300)
      client.write (Bytes.ofString "GET / HTTP/1.1\r\nHo")
      let _ ← IO.wait peer
      let failed ← try
          let _ ← client.read 4096
          let _ ← client.read 4096
          pure false
        catch _ => pure true
      client.close
      return failed
    -- Once first, so that whatever the runtime opens once is in the baseline.
    let _ ← resetRound
    let before ← Net.openDescriptors
    let mut resets := 0
    for _ in [0:40] do
      if ← resetRound then resets := resets + 1
    let after ← Net.openDescriptors
    check "a connection reset by its peer is read as failed" (resets > 0) s!"{resets} of 40"
    check "and closing it gives its descriptor back"
      (after.getD 0 ≤ before.getD 0 + 2) s!"{before} before 40 resets, {after} after"

    -- A read in one task that sees the reset while the stream is closed from two others —
    -- its owner and the idle timer, say — at staggered moments around it: whichever way they
    -- interleave, no close asks for a shutdown of the failed socket, and nothing leaks.
    let raceRound (i : Nat) : IO Unit := do
      let peer ← acceptAndReset
      let client ← Net.Tcp.connect "127.0.0.1" port (idleSeconds := 300)
      client.write (Bytes.ofString "GET / HTTP/1.1\r\nHo")
      let reader ← IO.asTask (prio := .dedicated) do
        for _ in [0:3] do
          let b ← client.read 4096
          if b.size == 0 then break
      let _ ← IO.wait peer
      if i % 4 != 0 then IO.sleep (UInt32.ofNat (i % 4))
      let closers ← (List.range 2).mapM fun _ => IO.asTask (prio := .dedicated) client.close
      for c in closers do let _ ← IO.wait c
      let _ ← IO.wait reader
    raceRound 0
    let before ← Net.openDescriptors
    for i in [0:60] do raceRound i
    let after ← Net.openDescriptors
    check "closing from two tasks while a third reads the reset gives the descriptor back"
      (after.getD 0 ≤ before.getD 0 + 2) s!"{before} before 60 rounds, {after} after"

    -- An origin that does not speak TLS: the handshake fails, and the connection under it
    -- is closed then rather than when the idle timeout gets to it.
    let notTls : IO Unit := do
      let peer ← IO.asTask (prio := .dedicated) do
        let accepted ← IO.wait (← server.accept).result?
        if let some (.ok sock) := accepted then
          let s ← Net.Tcp.ofSocket sock "origin"
          s.write (Bytes.ofString "HTTP/1.1 400 Bad Request\r\nContent-Length: 0\r\n\r\n")
          s.close
      try
        let s ← Net.openOrigin clientCtx "https" "127.0.0.1" port (idleSeconds := 300)
        s.close
      catch _ => pure ()
      let _ ← IO.wait peer
    notTls
    let before ← Net.openDescriptors
    for _ in [0:40] do notTls
    let after ← Net.openDescriptors
    check "a failed TLS handshake with an origin gives its descriptor back"
      (after.getD 0 ≤ before.getD 0 + 2) s!"{before} before 40 handshakes, {after} after"

    -- A peer that connects and never reads, while kleis writes more than the two sockets'
    -- buffers hold: the send stays pending, and a graceful shutdown would wait behind it for
    -- as long as the peer stays.  Past the deadline the socket is closed anyway, which fails
    -- the blocked write and gives the descriptor back.  The peers are still connected when
    -- the descriptors are counted, so each holds one of its own.
    let flood := ByteArray.mk (Array.replicate (64 * 1024 * 1024) (0x61 : UInt8))
    let stalled (idleSeconds closeGraceSeconds : Nat) (closeIt : Bool) :
        IO (Std.Internal.UV.TCP.Socket × Except String Unit × Nat × Task (Except IO.Error
          (Except String Unit))) := do
      let peer ← IO.asTask (prio := .dedicated) do
        match ← IO.wait (← server.accept).result? with
        | some (.ok sock) => pure sock
        | some (.error e) => throw e
        | none => throw (IO.userError "the accept was dropped")
      let s ← Net.Tcp.connect "127.0.0.1" port idleSeconds closeGraceSeconds
      let peerSock ← IO.ofExcept (← IO.wait peer)
      let writer ← IO.asTask (prio := .dedicated) do
        try s.write flood; pure (Except.ok ()) catch e => pure (Except.error (toString e))
      -- Long enough for the write to fill both buffers and stall.
      IO.sleep 300
      let t0 ← IO.monoMsNow
      if closeIt then s.close
      -- Bounded, so that a write left blocked fails the check rather than hanging the run;
      -- closing the peer, which the caller does, ends it then.
      let timeout ← IO.asTask (prio := .dedicated) do
        IO.sleep 15000
        return Except.error "the write was still blocked after 15 s"
      let wrote ← IO.ofExcept (← IO.waitAny [writer, timeout])
      return (peerSock, wrote, (← IO.monoMsNow) - t0, writer)
    let (warm, _, _, _) ← stalled 0 1 true
    warm.close
    let before ← Net.openDescriptors
    let mut peers := #[]
    let mut writers := #[]
    let mut failures := 0
    let mut slowest := 0
    let mut fastest := 1000000
    for _ in [0:5] do
      let (peerSock, wrote, waited, writer) ← stalled 0 1 true
      peers := peers.push peerSock
      writers := writers.push writer
      if let .error e := wrote then
        if (e.splitOn "still blocked").length == 1 then failures := failures + 1
      slowest := slowest.max waited
      fastest := fastest.min waited
    let after ← Net.openDescriptors
    check "a write to a peer that never reads fails once the stream is closed"
      (failures == 5) s!"{failures} of 5"
    check "after the shutdown deadline" (fastest ≥ 500 && slowest < 10000)
      s!"{fastest} ms to {slowest} ms"
    check "and closing it gives its descriptor back while the peer stays"
      (after.getD 0 ≤ before.getD 0 + peers.size + 2)
      s!"{before} before 5 stalled peers, {after} after"
    for p in peers do p.close
    for w in writers do let _ ← IO.wait w

    -- The idle timer closes such a stream without waiting for a shutdown at all, and the
    -- blocked write fails with the reason.
    IO.sleep 200
    let before ← Net.openDescriptors
    peers := #[]
    writers := #[]
    let mut idleFailures := 0
    let mut said := ""
    slowest := 0
    for _ in [0:4] do
      let (peerSock, wrote, waited, writer) ← stalled 1 300 false
      peers := peers.push peerSock
      writers := writers.push writer
      slowest := slowest.max waited
      match wrote with
      | .error e => if (e.splitOn "idle_timeout_seconds").length != 1 then
          idleFailures := idleFailures + 1 else said := e
      | .ok () => said := "the write succeeded"
    let after ← Net.openDescriptors
    check "a write the idle timer cuts off fails with the reason" (idleFailures == 4)
      s!"{idleFailures} of 4: {said}"
    check "after the idle timeout, not the shutdown deadline" (slowest < 10000) s!"{slowest} ms"
    check "and the idle close gives the descriptor back while the peer stays"
      (after.getD 0 ≤ before.getD 0 + peers.size + 2)
      s!"{before} before 4 stalled peers, {after} after"
    for p in peers do p.close
    for w in writers do let _ ← IO.wait w

end KleisTests
