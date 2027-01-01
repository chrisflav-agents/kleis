import KleisTests.Specs

/-! # Approvals

The `approve` effect, the held-request lifecycle, and the binding of a tap to the bytes it
approves — run end to end through the real proxy path (`Proxy.forward`), against a local origin
that counts what reaches it, with a software P-256 "security key" signing the assertions a
browser would post. -/

namespace KleisTests

open Kleis LeanBiscuit
open LeanBiscuit.Token (Biscuit)

/-- A service on the loopback, for a local origin. -/
private def localManifest : String :=
"name  = \"local\"
hosts = [\"127.0.0.1\"]

[[decoder]]
media   = [\"application/json\"]
decoder = \"json\"

[[route]]
match = \"POST 127.0.0.1 /send\"
emit  = ['operation(\"send\")']

[[route]]
match = \"POST 127.0.0.1 /note\"
emit  = ['operation(\"note\")']
"

/-- A grant that holds every send for approval and lets notes through. -/
private def localGrant : String :=
"name = \"local\"
service = \"local\"
anonymous = true
datalog = '''
// A comment saying approve if nothing; and a string \"approve if\" that is not a policy.
note_text(\"approve if\") <- operation(\"note\");
approve if operation(\"send\");
allow if operation(\"note\");
'''
"

/-- A software authenticator: a P-256 key, and its counter. -/
private structure Key where
  secret : Bytes
  credentialId : Bytes
  counter : IO.Ref Nat

private def mkKey (seed : UInt8) : IO Key := do
  return { secret := Bytes.ofList (List.replicate 31 0 ++ [seed])
           credentialId := Bytes.ofString s!"test-key-{seed}", counter := ← IO.mkRef 0 }

private def Key.approver (k : Key) (name : String) : Approval.Approver :=
  { name, credentialId := k.credentialId
    publicKey := { algorithm := .es256, bytes := (P256.publicKeyOfSecret k.secret).get! }
    signCount := 0, backupEligible := false, userHandle := Proxy.enrolUserHandle, created := 0 }

/-- What a browser would post after the key signed `challenge` for `origin` and `rpId`. -/
private def Key.assert (k : Key) (challenge : Bytes) (origin rpId : String)
    (flags : UInt8 := 0x01) : IO Json := do
  let n ← k.counter.modifyGet fun c => (c + 1, c + 1)
  let clientData := Bytes.ofString s!"\{\"type\":\"webauthn.get\",\"challenge\":\"{WebAuthn.Base64Url.encode challenge}\",\"origin\":\"{origin}\",\"crossOrigin\":false}"
  let authData := Sha256.hash (Bytes.ofString rpId) ++ ByteArray.mk #[flags] ++ (Approval.u64be n).extract 4 8
  let signature := (P256.sign k.secret (authData ++ Sha256.hash clientData)).get!
  return .obj [("credential_id", .str (Base64.encodeUrl k.credentialId)),
               ("client_data", .str (Base64.encodeUrl clientData)),
               ("authenticator_data", .str (Base64.encodeUrl authData)),
               ("signature", .str (Base64.encodeUrl signature))]

/-- An origin on the loopback that answers every request `201 ok` and counts them, until it
is sent `STOP`. -/
private def startOrigin : IO (Nat × IO.Ref (List String) × Task (Except IO.Error Unit)) := do
  let (server, port16) ← Net.Tcp.listen "127.0.0.1" 0
  let port := port16.toNat
  let seen ← IO.mkRef ([] : List String)
  let task ← IO.asTask (prio := .dedicated) do
    let mut running := true
    for _ in [0:100] do
      if !running then break
      let conn ← Net.Tcp.accept server
      let mut buf := ByteArray.empty
      for _ in [0:1000] do
        let chunk ← conn.read 65536
        if chunk.size == 0 then break
        buf := buf ++ chunk
        let text := Kleis.Bytes.toStringLossy buf
        if text.startsWith "STOP" then break
        match Str.splitOnce? text "\r\n\r\n" with
        | some (head, body) =>
          let len := ((head.splitOn "\r\n").findSome? fun l =>
            let l := Str.toLowerAscii l
            if l.startsWith "content-length:" then (Str.trim (l.drop 15).toString).toNat? else none).getD 0
          if body.utf8ByteSize ≥ len then break
        | none => pure ()
      let text := Kleis.Bytes.toStringLossy buf
      if text.startsWith "STOP" then running := false
      else
        seen.modify (· ++ [text])
        try conn.write (Bytes.ofString "HTTP/1.1 201 Created\r\ncontent-type: text/plain\r\ncontent-length: 2\r\nconnection: close\r\n\r\nok")
        catch _ => pure ()
      conn.close
  return (port, seen, task)

private def stopOrigin (port : Nat) (task : Task (Except IO.Error Unit)) : IO Unit := do
  let c ← Net.Tcp.connect "127.0.0.1" (UInt16.ofNat port)
  c.write (Bytes.ofString "STOP")
  c.close
  let _ ← IO.wait task

/-- A context over an in-memory registry, for a daemon on `listenPort` whose approval page is
on `http://localhost:<listenPort>`. -/
private def testContext (listenPort : Nat) : IO Proxy.Context := do
  let manifest ← IO.ofExcept (Service.Manifest.ofToml localManifest)
  let grant ← IO.ofExcept (Policy.Grant.ofToml localGrant)
  let root ← match (fixedKey 7).publicKey with
    | .ok k => pure k
    | .error _ => throw (IO.userError "no root key")
  return {
    config := { (default : Config) with
      listenPort := UInt16.ofNat listenPort, upstreamIdleSeconds := 0 }
    registry := ← IO.mkRef { manifests := #[manifest], grants := #[grant] }
    rootPublic := root
    ca := ← Ca.Cache.create (← Ca.loadOrCreateRoot)
    clientCtx := ← Net.Tls.mkClientContext ""
    credentials := ← Credential.Cache.create
    revocations := ← IO.mkRef { ids := [] }
    counter := ← IO.mkRef 0
    audit := ← AuditLog.create
    pool := ← Proxy.Pool.create 0
    memory := ← Proxy.Memory.load
    declared := ← IO.mkRef #[] }

/-- Send one request through `Proxy.forward`, as a client would, and return what it was told. -/
private def through (ctx : Proxy.Context) (token : Biscuit) (port : Nat) (path body : String) :
    IO String := do
  let raw := s!"POST http://127.0.0.1:{port}{path} HTTP/1.1\r\nhost: 127.0.0.1:{port}\r\n\
    content-type: application/json\r\ncontent-length: {body.utf8ByteSize}\r\n\r\n{body}"
  let (wire, consumed) ← match Http.readRequest (Bytes.ofString raw) with
    | .done w c => pure (w, c)
    | _ => throw (IO.userError "the test request does not parse")
  let input ← IO.mkRef ByteArray.empty
  let output ← IO.mkRef ByteArray.empty
  let job : Proxy.Job := {
    client := Net.Stream.ofBuffers input output, wire
    pipelined := Bytes.drop (Bytes.ofString raw) consumed, scheme := "http", tunnel := none
    token, clientIp := "127.0.0.1" }
  let _ ← Proxy.forward ctx job
  return Kleis.Bytes.toStringLossy (← output.get)

/-- The approval id a held response names. -/
private def approvalIdOf (response : String) : Option String :=
  (response.splitOn "\r\n").findSome? fun l =>
    if l.startsWith "x-kleis-approval: " then some (l.drop 18).toString else none

/-- Post to the approver's side, as the page's script does, and read the answer. -/
private def postToPage (c : Proxy.Context) (target : String) (body : Json) : IO String := do
  let bytes := Bytes.ofString (Json.render body)
  let out ← IO.mkRef ByteArray.empty
  Proxy.handleApprovalUi c (Net.Stream.ofBuffers (← IO.mkRef ByteArray.empty) out)
    { method := "POST", target, version := "HTTP/1.1"
      headers := #[("content-type", "application/json")], framing := .length bytes.size }
    bytes "127.0.0.1"
  return Kleis.Bytes.toStringLossy (← out.get)

/-- Going back to where the approver came from: which return URLs are taken, and the page's
link back. -/
def approvalReturnTests (plain : Approval.Held) : IO Unit := do
  group "approvals: going back to where the approver came from"
  let inbox := ["https://inbox.example.org"]
  checkEq "an allowed origin is accepted, its fragment dropped"
    (ReturnUrl.accept? inbox "https://inbox.example.org/items?view=all#top")
    (some "https://inbox.example.org/items?view=all")
  checkEq "the scheme and host compare without regard to case, and :443 is the default port"
    (ReturnUrl.accept? inbox "HTTPS://Inbox.Example.org:443/a") (some "https://inbox.example.org/a")
  checkEq "a bare origin is accepted" (ReturnUrl.accept? inbox "https://inbox.example.org")
    (some "https://inbox.example.org")
  for bad in ["https://evil.example.org/", "http://inbox.example.org/", "//evil.example.org/x",
      "/local/path", "javascript:alert(1)", "JavaScript://inbox.example.org/%0aalert(1)",
      "https://inbox.example.org@evil.example.org/", "https://user@inbox.example.org/",
      "https://inbox.example.org.evil.example.org/", "https://inbox.example.org:8443/",
      "https:/inbox.example.org/", "https:\\\\inbox.example.org/", "https://inbox.example.org\\@evil.org/",
      " https://inbox.example.org/", "https://inbox.example.org/a b", "https://inbox.example.org/\n",
      "https://inbox.example.org%2eevil.org/", "https://", "", "data:text/html,x"] do
    check s!"`{bad}` is ignored" (ReturnUrl.accept? inbox bad).isNone
  checkEq "the return URL is read from the target's query"
    (ReturnUrl.ofTarget? inbox "/.kleis/approve/ab?return=https%3A%2F%2Finbox.example.org%2Fq%3Fx%3D1")
    (some "https://inbox.example.org/q?x=1")
  check "and ignored when no origin is configured"
    (ReturnUrl.ofTarget? [] "/.kleis/approve/ab?return=https%3A%2F%2Finbox.example.org%2F").isNone
  check "or when given twice"
    (ReturnUrl.ofTarget? inbox "/.kleis/approve/ab?return=https://inbox.example.org/&return=https://inbox.example.org/").isNone
  checkEq "the outcome is written as a fragment"
    (ReturnUrl.withOutcome "https://inbox.example.org/q" "ab12" "denied")
    "https://inbox.example.org/q#approval=ab12:denied"
  match Config.ofToml "[approvals]\nreturn_origins = [\"https://Inbox.Example.org/\", \"https://b.example.org:8443\"]\n" with
  | .ok c =>
    checkEq "return origins are read, normalized" c.approvals.returnOrigins
      ["https://inbox.example.org", "https://b.example.org:8443"]
  | .error e => check "return origins are read" false e
  checkEq "and there are none by default" (default : Config).approvals.returnOrigins []
  for bad in ["http://inbox.example.org", "https://inbox.example.org/path", "inbox.example.org",
      "https://u@inbox.example.org", "*"] do
    check s!"a return origin `{bad}` is refused"
      (Config.ofToml s!"[approvals]\nreturn_origins = [\"{bad}\"]\n").toOption.isNone
  let pendingPage := Proxy.approvalPageHtml (default : Config) plain [] "n"
    (returnTo := some "https://inbox.example.org/q?a=1&b=\"2\"")
  check "the page links back, escaped"
    ((pendingPage.splitOn "href=\"https://inbox.example.org/q?a=1&amp;b=&quot;2&quot;\">Back to inbox.example.org").length > 1)
  check "and without a return URL it has no such link"
    (((Proxy.approvalPageHtml (default : Config) plain [] "n").splitOn "id=\"back\"").length == 1)
  let decidedPage := Proxy.approvalPageHtml (default : Config) { plain with id := "ab12", status := .denied } []
    "n" (returnTo := some "https://inbox.example.org/q")
  check "a decided request links back with its outcome"
    ((decidedPage.splitOn "href=\"https://inbox.example.org/q#approval=ab12:denied\"").length > 1)
  check "an unknown approval links back too"
    (((Proxy.notFoundPage "n" (some "https://inbox.example.org/")).splitOn "Back to inbox.example.org").length > 1)

/-- With an `approve` line written as a tap posts it. -/
private def asTap (action : String) : Json → Json
  | .obj fs => .obj (("action", .str action) :: fs)
  | j => j

/-- A token for the local grant issued to `bearer` at `issued`, valid for `lifetime`: two issued
alike at different times are the same identity under different revocation ids. -/
private def issuedToken (bearer : String) (issued : Nat) (lifetime : Nat := 3600)
    (issuedBy : Option String := none) : IO Biscuit := do
  let (t, _) ← IO.ofExcept (Token.issue (fixedKey 7)
    { grants := ["local"], bearer, lifetime, issuedBy } issued (fixedKey 9))
  return t

/-- A token's identity and expiry, read from the token itself. -/
def tokenIdentityTests : IO Unit := do
  group "approvals: a token's identity and expiry"
  let a ← issuedToken "rotating" 1700000000
  let b ← issuedToken "rotating" 1700000100
  let c ← issuedToken "someone-else" 1700000000
  check "two tokens issued alike are told apart by their revocation ids"
    ((Biscuit.revocationIdentifiers a).map Bytes.toHex != (Biscuit.revocationIdentifiers b).map Bytes.toHex)
  check "and are the same identity" (Token.identityOf? a).isSome
  checkEq "whatever their expiry" (Token.identityOf? a) (Token.identityOf? b)
  check "another bearer is another identity" (Token.identityOf? a != Token.identityOf? c)
  let narrowed ← IO.ofExcept (Token.attenuate a "check if operation(\"send\");" (fixedKey 11))
  checkEq "an attenuation keeps its parent's identity" (Token.identityOf? narrowed) (Token.identityOf? a)
  let withChecks (checks : List Builder.Check) : IO Biscuit := do
    let (t, _) ← IO.ofExcept (Token.issue (fixedKey 7)
      { grants := ["local"], bearer := "rotating", lifetime := 3600, extraChecks := checks }
      1700000000 (fixedKey 9))
    pure t
  let narrowedAtIssue ← withChecks [{ Token.expiryCheck 5 with kind := .all }]
  check "a token issued with other checks is another identity"
    (Token.identityOf? narrowedAtIssue != Token.identityOf? a)
  checkEq "a token's expiry is read from it" (Token.expiryOf? a) (some 1700003600)
  checkEq "the earliest of its blocks'" (Token.expiryOf? (← withChecks [Token.expiryCheck 5])) (some 5)
  checkEq "only an unattenuated token speaks for its identity"
    (Token.ownIdentity? narrowed, Token.ownIdentity? a) (none, Token.identityOf? a)
  let derived ← IO.ofExcept ((Biscuit.append a (fixedKey 12)
    { checks := [Token.expiryCheck 1700000060] }).mapError TokenError.toString)
  checkEq "a derived token's own expiry counts" (Token.expiryOf? derived) (some 1700000060)
  check "nor does a token whose bearer was left to the default"
    ((Token.identityOf? (← issuedToken "unnamed" 1700000000)).isNone &&
     (Token.identityOf? (← issuedToken "orch:unnamed" 1700000000 (issuedBy := some "orch"))).isNone)
  check "an issuer's token with a bearer named has one"
    (Token.identityOf? (← issuedToken "orch:job-7" 1700000000 (issuedBy := some "orch"))).isSome
  check "a token without a bearer has no identity"
    (Token.identityOf? (← IO.ofExcept ((Biscuit.create (fixedKey 7) (fixedKey 9)
      (← IO.ofExcept ((LeanBiscuit.Token.BlockBuilder.code {} "grant(\"local\");").mapError (·.toString)))).mapError
      TokenError.toString))).isNone

/-- A held request whose token is revoked, or past its own expiry, no longer waits; and a
bearer whose token was replaced by another issued alike still finds, and may withdraw, what
the earlier one asked for — but nobody else does. -/
def revokedHoldTests (ctx : Proxy.Context) (key : Key) (port : Nat) (seen : IO.Ref (List String)) :
    IO Unit := do
  group "approvals: held requests of revoked tokens, and of earlier tokens"
  let originUrl := ctx.config.approvalOrigin
  let now ← Store.now
  let input ← IO.mkRef ByteArray.empty
  let api (t : Biscuit) (method path : String) : IO String := do
    let out ← IO.mkRef ByteArray.empty
    Proxy.handleApprovalApi ctx (Net.Stream.ofBuffers input out) method path t
    return Kleis.Bytes.toStringLossy (← out.get)
  let pageOf (id : String) : IO String := do
    let out ← IO.mkRef ByteArray.empty
    Proxy.handleApprovalUi ctx (Net.Stream.ofBuffers input out)
      { method := "GET", target := s!"/.kleis/approve/{id}", version := "HTTP/1.1"
        headers := #[], framing := .empty } ByteArray.empty "127.0.0.1"
    return Kleis.Bytes.toStringLossy (← out.get)
  let has (s part : String) : Bool := (s.splitOn part).length > 1
  let status (id : String) : IO (Option String) := return (← Approval.load? id).map (·.status.name)
  let sendsBefore := ((← seen.get).filter (·.startsWith "POST /send")).length

  -- Revoked: the pending request is withdrawn when the revocation is seen; a decided one is not.
  let old ← issuedToken "rotating" (now - 60)
  let some idP := approvalIdOf (← through ctx old port "/send" "{\"to\": [\"p@example.org\"]}")
    | check "a request of the earlier token is held" false
  let some idQ := approvalIdOf (← through ctx old port "/send" "{\"to\": [\"q@example.org\"]}")
    | check "and another" false
  let some hp ← Approval.load? idP | check "it is stored" false
  checkEq "the token's expiry is kept with it" hp.tokenExpires (some (now - 60 + 3600))
  checkEq "and its identity" hp.identity (Token.identityOf? old)
  let some hq ← Approval.load? idQ | check "the other is stored" false
  let deny ← key.assert (Approval.challenge idQ .deny (Approval.digest hq.request)) originUrl "localhost"
  let (sq, _) ← Proxy.decide ctx idQ (asTap "deny" deny) "127.0.0.1"
  checkEq "the other is denied" sq 200

  -- Rotated: a new token issued alike sees the earlier one's requests, and may withdraw them.
  let new ← issuedToken "rotating" now
  let some idR := approvalIdOf (← through ctx old port "/send" "{\"to\": [\"r@example.org\"]}")
    | check "a third request of the earlier token is held" false
  check "the new token lists the earlier one's requests"
    (has (← api new "GET" "/.kleis/v1/approvals") idP)
  check "and reads one" ((← api new "GET" s!"/.kleis/v1/approvals/{idP}").startsWith "HTTP/1.1 200")
  let withdrawn ← api new "DELETE" s!"/.kleis/v1/approvals/{idR}"
  check "and may withdraw one" (withdrawn.startsWith "HTTP/1.1 200")
  checkEq "which is then withdrawn" (← status idR) (some "withdrawn")
  let stranger ← issuedToken "someone-else" now
  check "a token of another identity gets no such approval"
    (has (← api stranger "GET" s!"/.kleis/v1/approvals/{idP}") "no such approval")
  check "nor lists it" (!has (← api stranger "GET" "/.kleis/v1/approvals") idP)
  check "nor withdraws it" (has (← api stranger "DELETE" s!"/.kleis/v1/approvals/{idP}") "no such approval")
  let narrowed ← IO.ofExcept ((Biscuit.append new (fixedKey 44) {}).mapError TokenError.toString)
  check "nor does a token derived from the new one: siblings share an identity, and stay apart"
    ((← api narrowed "GET" s!"/.kleis/v1/approvals/{idP}").startsWith "HTTP/1.1 404")
  let oldTask ← IO.ofExcept ((Biscuit.append old (fixedKey 45) {}).mapError TokenError.toString)
  let some idT := approvalIdOf (← through ctx oldTask port "/send" "{\"to\": [\"t@example.org\"]}")
    | check "a request of a token derived from the earlier one is held" false
  check "a request a derived token made is that task's, not the new token's"
    ((← api new "GET" s!"/.kleis/v1/approvals/{idT}").startsWith "HTTP/1.1 404")
  checkEq "which leaves it pending" (← status idP) (some "pending")
  check "the page offers a tap while it is pending" (has (← pageOf idP) "Approve with security key")

  -- The earlier token is revoked: the daemon withdraws its pending request when it sees that.
  ctx.revocations.set { ids := hp.revocationIds }
  Proxy.voidDeadApprovals ctx (← Approval.listMeta) (← Store.now)
  let some hp ← Approval.load? idP | check "still stored" false
  checkEq "a request whose token is revoked is withdrawn" hp.status.name "withdrawn"
  -- These tokens were never recorded as issued, so their identity has no other valid token
  -- (`rotationTests` has the identity outlive the token).
  checkEq "and says why" (hp.result.bind (·.error)) (some (Approval.identityGone Approval.tokenRevoked))
  checkEq "a decided one is unaffected" (← status idQ) (some "denied")
  check "and keeps no such reason" ((← Approval.load? idQ).bind (·.result)).isNone
  let listed ← api new "GET" "/.kleis/v1/approvals"
  check "the new token's list shows it withdrawn, and why"
    (has listed idP && has listed "\"withdrawn\"" && has listed "token has been revoked")
  let polled ← api new "GET" s!"/.kleis/v1/approvals/{idP}"
  check "and so does polling it" (has polled "\"status\": \"withdrawn\"" && has polled "token has been revoked")
  let page ← pageOf idP
  check "the page says the token has been revoked"
    (has page "this request&#39;s token has been revoked")
  check "and offers no tap" (!has page "Approve with security key" && !has page "id=\"approve\"")
  let tap ← key.assert (Approval.challenge idP .approve (Approval.digest hp.request)) originUrl "localhost"
  let (sp, ap) ← Proxy.decide ctx idP (asTap "approve" tap) "127.0.0.1"
  checkEq "a tap is refused" sp 409
  check "saying why" (has ((ap.str? "error").getD "") "token has been revoked")

  -- Seen lazily: revoked with nothing swept, the first look withdraws it.
  let lazy ← issuedToken "lazy" now
  let some idL := approvalIdOf (← through ctx lazy port "/send" "{\"to\": [\"l@example.org\"]}")
    | check "a request of another token is held" false
  let some hl ← Approval.load? idL | check "stored" false
  ctx.revocations.set { ids := hp.revocationIds ++ hl.revocationIds }
  checkEq "the CLI's view, which writes nothing, has it withdrawn"
    (let (st, why) := hl.standing (← ctx.revocations.get).ids (← Store.now); (st.name, why))
    ("withdrawn", some (Approval.identityGone Approval.tokenRevoked))
  checkEq "the record is still pending until the daemon looks" (← status idL) (some "pending")
  check "the page, opened, says it is revoked" (has (← pageOf idL) "token has been revoked")
  checkEq "and that look withdrew it" (← status idL) (some "withdrawn")
  ctx.revocations.set { ids := [] }

  -- Past the token's own expiry, likewise.
  let some idX := approvalIdOf (← through ctx new port "/send" "{\"to\": [\"x@example.org\"]}")
    | check "a request of the new token is held" false
  let _ ← Approval.transition idX fun h => .ok { h with tokenExpires := some (now - 1) }
  let some hx ← Proxy.current ctx idX | check "stored" false
  checkEq "a request whose token has expired is withdrawn" hx.status.name "withdrawn"
  checkEq "and says so" (hx.result.bind (·.error)) (some (Approval.identityGone Approval.tokenExpired))
  checkEq "none of these reached the origin"
    ((← seen.get).filter (·.startsWith "POST /send")).length sendsBefore

/-- Tokens an issuer minted without naming the bearer are two principals, not one identity: they
neither see nor withdraw each other's held requests.  Two named alike are one, and see each
other's — but not what the origin sent back.  And a withdrawal of a dead token's request is
audited once, however many look at it at the same time. -/
def issuerIdentityTests (ctx : Proxy.Context) (port : Nat) : IO Unit := do
  group "approvals: identities of tokens an issuer minted"
  let now ← Store.now
  let input ← IO.mkRef ByteArray.empty
  let api (t : Biscuit) (method path : String) : IO String := do
    let out ← IO.mkRef ByteArray.empty
    Proxy.handleApprovalApi ctx (Net.Stream.ofBuffers input out) method path t
    return Kleis.Bytes.toStringLossy (← out.get)
  let has (s part : String) : Bool := (s.splitOn part).length > 1
  let status (id : String) : IO (Option String) := return (← Approval.load? id).map (·.status.name)

  -- Two jobs, each minted a token by the same issuer, alike, the bearer left out.
  let jobA ← issuedToken "orch:unnamed" (now - 30) (issuedBy := some "orch")
  let jobB ← issuedToken "orch:unnamed" now (issuedBy := some "orch")
  let some idA := approvalIdOf (← through ctx jobA port "/send" "{\"to\": [\"a@example.org\"]}")
    | check "job A's request is held" false
  checkEq "it is filed under no identity" ((← Approval.load? idA).bind (·.identity)) none
  check "job B does not list it" (!has (← api jobB "GET" "/.kleis/v1/approvals") idA)
  check "nor reads it" (has (← api jobB "GET" s!"/.kleis/v1/approvals/{idA}") "no such approval")
  check "nor withdraws it" (has (← api jobB "DELETE" s!"/.kleis/v1/approvals/{idA}") "no such approval")
  checkEq "which leaves it pending" (← status idA) (some "pending")
  let some idB := approvalIdOf (← through ctx jobB port "/send" "{\"to\": [\"b@example.org\"]}")
    | check "job B's request is held" false
  check "and job A gets none of job B's"
    (has (← api jobA "GET" s!"/.kleis/v1/approvals/{idB}") "no such approval" &&
     !has (← api jobA "GET" "/.kleis/v1/approvals") idB &&
     has (← api jobA "DELETE" s!"/.kleis/v1/approvals/{idB}") "no such approval")
  check "while each still has its own" ((← api jobA "GET" s!"/.kleis/v1/approvals/{idA}").startsWith "HTTP/1.1 200")

  -- The issuer named the bearer: a rotated token of that bearer sees the earlier one's.
  let first ← issuedToken "orch:job-7" (now - 30) (issuedBy := some "orch")
  let second ← issuedToken "orch:job-7" now (issuedBy := some "orch")
  let some idN := approvalIdOf (← through ctx first port "/send" "{\"to\": [\"n@example.org\"]}")
    | check "a named bearer's request is held" false
  check "the same named bearer's next token lists it"
    (has (← api second "GET" "/.kleis/v1/approvals") idN)
  -- Say it was sent: the token that made it reads what came back, the next token only the status.
  let _ ← Approval.transition idN fun h => .ok { h with
    status := .executed, result := some { status := some 201, body := "secret-body".toUTF8
                                          headers := #[("x-secret", "s3")] } }
  let own ← api first "GET" s!"/.kleis/v1/approvals/{idN}"
  check "the token that made it reads what came back" (has own "secret-body" && has own "x-secret")
  let other ← api second "GET" s!"/.kleis/v1/approvals/{idN}"
  check "the next token reads where it stands" (other.startsWith "HTTP/1.1 200" && has other "\"executed\"")
  check "and the origin's status" (has other "201")
  check "but not what the origin sent back" (!has other "secret-body" && !has other "x-secret")
  let listed ← api second "GET" "/.kleis/v1/approvals"
  check "nor does its list" (has listed idN && !has listed "secret-body" && !has listed "x-secret")
  let some idW := approvalIdOf (← through ctx first port "/send" "{\"to\": [\"w@example.org\"]}")
    | check "another is held" false
  check "and the next token may withdraw one"
    ((← api second "DELETE" s!"/.kleis/v1/approvals/{idW}").startsWith "HTTP/1.1 200")
  checkEq "which is then withdrawn" (← status idW) (some "withdrawn")

  -- Revoked, and looked at from everywhere at once: withdrawn, and audited, once.
  let some idV := approvalIdOf (← through ctx second port "/send" "{\"to\": [\"v@example.org\"]}")
    | check "a request of the next token is held" false
  let some hv ← Approval.load? idV | check "stored" false
  ctx.revocations.set { ids := hv.revocationIds }
  let tasks ← (List.range 6).mapM fun i => IO.asTask (prio := .dedicated) do
    match i % 3 with
    | 0 => Proxy.voidDeadApprovals ctx (← Approval.listMeta) (← Store.now)
    | 1 => discard (Proxy.current ctx idV)
    | _ => discard (Proxy.voidIfDead ctx idV (← Store.now))
  for t in tasks do discard (IO.wait t)
  Proxy.voidDeadApprovals ctx (← Approval.listMeta) (← Store.now)
  discard (Proxy.current ctx idV)
  ctx.revocations.set { ids := [] }
  checkEq "the revoked token's request is withdrawn" (← status idV) (some "withdrawn")
  let log := (← Store.read? (← Dirs.auditLog)).getD ""
  let entries := (log.splitOn "\n").filter fun l =>
    has l s!"\"id\": \"{idV}\"" && has l "\"event\": \"withdrawn\""
  checkEq "and that is audited exactly once" entries.length 1

/-- A held request is decided again when approved: a grant changed since to refuse it, and it
is not sent. -/
def redecidedTests (ctx : Proxy.Context) (key : Key) (port : Nat) (seen : IO.Ref (List String))
    (token : Biscuit) : IO Unit := do
  let originUrl := ctx.config.approvalOrigin
  let rf ← through ctx token port "/send" "{\"to\": [\"f@example.org\"]}"
  let some idF := approvalIdOf rf | check "F is held" false rf
  let some hf ← Approval.load? idF | check "F is stored" false
  let refusing ← IO.ofExcept (Policy.Grant.ofToml (localGrant.replace "approve if operation(\"send\");\n" ""))
  let registry ← ctx.registry.get
  let changedRegistry ← IO.mkRef { registry with grants := #[refusing] }
  let changed : Proxy.Context := { ctx with registry := changedRegistry }
  let tapF ← key.assert (Approval.challenge idF .approve (Approval.digest hf.request)) originUrl "localhost"
  let (_, af) ← Proxy.decide changed idF (match tapF with
    | .obj fs => .obj (("action", .str "approve") :: fs) | j => j) "127.0.0.1"
  checkEq "a request its grant refuses since is not sent" (af.str? "status") (some "failed")
  checkEq "and the origin never saw it" ((← seen.get).filter (·.startsWith "POST /send")).length 1

/-- A token for the local grant, issued and recorded as the daemon records what it mints
(`Token.recordIssued`, with the token's identity), so that the identity is known to have a valid
token while this one is. -/
private def recordedToken (bearer : String) (issued : Nat) (lifetime : Nat := 3600)
    (issuedBy : Option String := none) : IO Biscuit := do
  let (t, r) ← IO.ofExcept (Token.issue (fixedKey 7)
    { grants := ["local"], bearer, lifetime, issuedBy } issued (← Store.randomBytes 32 >>= fun b =>
      IO.ofExcept ((PrivateKey.ofBytes .ed25519 b).mapError (·.toString))))
  Token.recordIssued { r with identity := Token.ownIdentity? t }
  return t

/-- Held requests are bound to the identity and the grant, not to the token: they survive the
token's rotation until their own expiry, are decided again as the identity's current token and
grant would decide them, and die with the identity. -/
def rotationTests (ctx : Proxy.Context) (key : Key) (port : Nat) (seen : IO.Ref (List String)) :
    IO Unit := do
  group "approvals: held requests outlive the token's rotation, not the identity"
  let originUrl := ctx.config.approvalOrigin
  let input ← IO.mkRef ByteArray.empty
  let api (t : Biscuit) (method path : String) : IO String := do
    let out ← IO.mkRef ByteArray.empty
    Proxy.handleApprovalApi ctx (Net.Stream.ofBuffers input out) method path t
    return Kleis.Bytes.toStringLossy (← out.get)
  let pageOf (id : String) : IO String := do
    let out ← IO.mkRef ByteArray.empty
    Proxy.handleApprovalUi ctx (Net.Stream.ofBuffers input out)
      { method := "GET", target := s!"/.kleis/approve/{id}", version := "HTTP/1.1"
        headers := #[], framing := .empty } ByteArray.empty "127.0.0.1"
    return Kleis.Bytes.toStringLossy (← out.get)
  let has (s part : String) : Bool := (s.splitOn part).length > 1
  let status (id : String) : IO (Option String) := return (← Approval.load? id).map (·.status.name)
  let sends : IO Nat := return ((← seen.get).filter (·.startsWith "POST /send")).length
  let sentTo (who : String) : IO Nat :=
    return ((← seen.get).filter fun s => s.startsWith "POST /send" && has s who).length
  let tap (c : Proxy.Context) (id : String) : IO (Nat × Json) := do
    let some h ← Approval.load? id | return (404, .null)
    let a ← key.assert (Approval.challenge id .approve (Approval.digest h.request)) originUrl "localhost"
    Proxy.decide c id (asTap "approve" a) "127.0.0.1"
  let revoke (t : Biscuit) : IO Unit := do
    let ids := (Biscuit.revocationIdentifiers t).map Bytes.toHex
    ctx.revocations.modify fun r => { r with ids := r.ids ++ ids }
    Proxy.voidDeadApprovals ctx (← Approval.listMeta) (← Store.now)
  -- Bearers of their own, each run: the issued records outlive a run, as the test home does.
  let run ← Store.randomId 4
  let now ← Store.now

  checkEq "a held request still expires by `approvals.ttl`, 24 hours unless configured"
    (default : Config).approvals.ttl 86400
  let first ← recordedToken s!"ops-{run}" now
  let identity := Token.ownIdentity? first
  let firstRecord ← Token.findIssuedExactly?
    (((Biscuit.revocationIdentifiers first).head?.map Bytes.toHex).getD "")
  check "an issued token's record keeps its identity"
    (firstRecord.bind (·.identity) == identity && identity.isSome)

  -- Rotation between hold and tap: the next token is issued, the first revoked; the request
  -- waits, and is sent, once, when approved.
  let some idA := approvalIdOf (← through ctx first port "/send" "{\"to\": [\"rot-a@example.org\"]}")
    | check "a request of the first token is held" false
  let some ha ← Approval.load? idA | check "stored" false
  checkEq "bound to the identity" ha.identity identity
  checkEq "and to the grant" ha.grant "local"
  let firstId := ((Biscuit.revocationIdentifiers first).head?.map Bytes.toHex).getD "?"
  let validPage ← pageOf idA
  check "the page names the token that made the request, and when it was issued"
    (has validPage firstId && has validPage s!"issued {Proxy.showTime now}")
  check "and, while it is valid, says nothing of deciding it as another token"
    (!has validPage "no longer valid")
  let second ← recordedToken s!"ops-{run}" (now + 1)
  revoke first
  checkEq "the first token revoked, the next valid: the request still waits" (← status idA) (some "pending")
  let rotatedPage ← pageOf idA
  check "the page still offers a tap" (has rotatedPage "Approve with security key")
  check "it says the token that made it is revoked"
    (has rotatedPage firstId && has rotatedPage (Proxy.htmlEscape s!"no longer valid: {Approval.tokenRevoked}"))
  check "and that approved, it is decided as the identity's current token"
    (has rotatedPage "decided as the current token of the same identity")
  check "the next token sees it pending"
    (has (← api second "GET" s!"/.kleis/v1/approvals/{idA}") "\"status\": \"pending\"")
  let revokedNow := (← ctx.revocations.get).ids
  let live ← Token.liveRecordOf? identity.get! revokedNow now
  checkEq "a valid token of the identity is found, the next one"
    (live.map (·.revocationIds)) (some ((Biscuit.revocationIdentifiers second).map Bytes.toHex))
  checkEq "the CLI's view agrees"
    ((← Approval.load? idA).map fun h => (h.standing revokedNow now live.isSome).1.name)
    (some "pending")
  let before ← sends
  let (sa, aa) ← tap ctx idA
  checkEq "approved after the rotation, it is sent" (sa, aa.str? "status") (200, some "executed")
  checkEq "once" (← sends) (before + 1)
  checkEq "the request as it was held" (← sentTo "rot-a@example.org") 1
  let (sa2, _) ← tap ctx idA
  checkEq "a second tap on a sent request is refused" sa2 409
  checkEq "and sends nothing" (← sends) (before + 1)
  let again ← Proxy.decide ctx idA (asTap "approve"
    (← key.assert (Approval.challenge idA .approve (Approval.digest ha.request)) originUrl "localhost"))
    "127.0.0.1"
  checkEq "nor does replaying the approval" again.1 409
  checkEq "still sent once" (← sentTo "rot-a@example.org") 1

  -- The same identity sending the same bytes again gets the earlier approval back.
  let some idD := approvalIdOf (← through ctx second port "/send" "{\"to\": [\"rot-d@example.org\"]}")
    | check "a request of the next token is held" false
  let third ← recordedToken s!"ops-{run}" (now + 2)
  checkEq "the same bytes from the identity's next token are the same approval"
    (approvalIdOf (← through ctx third port "/send" "{\"to\": [\"rot-d@example.org\"]}")) (some idD)

  -- A token past its own expiry, rotated: decided as the identity's current token, whose own
  -- expiry has not passed.
  let brief ← recordedToken s!"ops-{run}" now (lifetime := 2)
  let some idB := approvalIdOf (← through ctx brief port "/send" "{\"to\": [\"rot-b@example.org\"]}")
    | check "a request of a short-lived token is held" false
  IO.sleep 3000
  checkEq "its token has expired, the identity has another: it waits" (← (Proxy.current ctx idB) >>= fun h => pure (h.map (·.status.name))) (some "pending")
  let (sb, ab) ← tap ctx idB
  checkEq "and approved, it is sent" (sb, ab.str? "status") (200, some "executed")
  checkEq "once" (← sentTo "rot-b@example.org") 1

  -- The grant narrowed between hold and tap, after a rotation: not sent, and both sides told.
  let some idN := approvalIdOf (← through ctx second port "/send" "{\"to\": [\"rot-n@example.org\"]}")
    | check "another request is held" false
  revoke second
  checkEq "rotated, it waits" (← status idN) (some "pending")
  let refusing ← IO.ofExcept (Policy.Grant.ofToml (localGrant.replace "approve if operation(\"send\");\n" ""))
  let narrowed : Proxy.Context := { ctx with
    registry := ← IO.mkRef { (← ctx.registry.get) with grants := #[refusing] } }
  let (sn, an) ← tap narrowed idN
  checkEq "approved under a grant that no longer admits it, it fails" (sn, an.str? "status") (200, some "failed")
  check "saying why" (has (((an.field? "result").bind (·.str? "error")).getD "") "refused")
  checkEq "and is not sent" (← sentTo "rot-n@example.org") 0
  let polled ← api third "GET" s!"/.kleis/v1/approvals/{idN}"
  check "the asker's current token reads that it failed, and why"
    (has polled "\"status\": \"failed\"" && has polled "refused")
  check "and so does the page" (has (← pageOf idN) "failed</span>: ")

  -- The grant renamed between hold and tap: the request names a grant that no longer exists,
  -- and the token's grant is not there to admit it.  Not sent.
  let some idG := approvalIdOf (← through ctx third port "/send" "{\"to\": [\"rot-g@example.org\"]}")
    | check "a request to rename the grant under is held" false
  let renamed ← IO.ofExcept (Policy.Grant.ofToml (localGrant.replace "name = \"local\"" "name = \"local-renamed\""))
  let renamedCtx : Proxy.Context := { ctx with
    registry := ← IO.mkRef { (← ctx.registry.get) with grants := #[renamed] } }
  let (sg, ag) ← tap renamedCtx idG
  checkEq "approved after its grant was renamed, it fails" (sg, ag.str? "status") (200, some "failed")
  checkEq "and is not sent" (← sentTo "rot-g@example.org") 0

  -- Its own expiry still ends it, rotation or not.
  let some idE := approvalIdOf (← through ctx third port "/send" "{\"to\": [\"rot-e@example.org\"]}")
    | check "a request to expire is held" false
  let _ ← Approval.transition idE fun h => .ok { h with expires := h.created }
  checkEq "past its own expiry it is expired" ((← Proxy.current ctx idE).map (·.status.name)) (some "expired")
  checkEq "and a tap is refused" (← tap ctx idE).1 409
  checkEq "nothing sent" (← sentTo "rot-e@example.org") 0

  -- Revocation of the identity between hold and tap: every token of it revoked, the request dies.
  let some idR := approvalIdOf (← through ctx third port "/send" "{\"to\": [\"rot-r@example.org\"]}")
    | check "a request to revoke is held" false
  revoke third
  revoke brief
  let some hr ← Approval.load? idR | check "stored" false
  checkEq "with no valid token of its identity left, it is withdrawn" hr.status.name "withdrawn"
  checkEq "saying why" (hr.result.bind (·.error)) (some (Approval.identityGone Approval.tokenRevoked))
  check "the page says so" (has (← pageOf idR) "no other token of the same identity is valid")
  let (sr, ar) ← tap ctx idR
  checkEq "a tap is refused" sr 409
  check "saying why" (has ((ar.str? "error").getD "") "no other token of the same identity")
  checkEq "nothing sent" (← sentTo "rot-r@example.org") 0

  -- The identity made again — a token issued to the same bearer, with the same grant and facts —
  -- after every token of it was revoked: what was withdrawn stays withdrawn.
  let again ← recordedToken s!"ops-{run}" (now + 3)
  checkEq "the same identity" (Token.ownIdentity? again) identity
  checkEq "a withdrawn request is not brought back by a new token of its identity"
    ((← Proxy.current ctx idR).map (·.status.name)) (some "withdrawn")
  checkEq "a tap on it is still refused" (← tap ctx idR).1 409
  let resent := approvalIdOf (← through ctx again port "/send" "{\"to\": [\"rot-r@example.org\"]}")
  check "the same bytes from the new token are a new request, not the withdrawn one"
    (resent.isSome && resent != some idR)
  checkEq "nothing sent" (← sentTo "rot-r@example.org") 0
  let some idRe := resent | check "held anew" false
  let some hre ← Approval.load? idRe | check "stored" false
  checkEq "waiting for a decision of its own" hre.status.name "pending"
  revoke again
  -- One that nothing looked at since the identity's last token expired is not withdrawn yet; a
  -- token of the identity issued before anything looks has it wait on, as across a late rotation
  -- (docs/design/approvals.md §5).
  let lapsing ← recordedToken s!"lapse-{run}" (← Store.now) (lifetime := 2)
  let some idLa := approvalIdOf (← through ctx lapsing port "/send" "{\"to\": [\"rot-la@example.org\"]}")
    | check "a request of a short-lived identity is held" false
  IO.sleep 3000
  let some hla ← Approval.load? idLa | check "stored" false
  checkEq "its only token expired, nothing has looked at it" hla.status.name "pending"
  let revival ← recordedToken s!"lapse-{run}" (← Store.now)
  checkEq "a token of the identity issued before anything looks: it waits on"
    ((← Proxy.current ctx idLa).map (·.status.name)) (some "pending")
  revoke revival
  checkEq "and once that one is revoked, it is withdrawn" (← status idLa) (some "withdrawn")

  -- And at send time: the identity revoked after the tap's record moved to `approved`, just
  -- before the request would go, and it is not sent.
  let late ← recordedToken s!"late-{run}" now
  let some idL := approvalIdOf (← through ctx late port "/send" "{\"to\": [\"rot-l@example.org\"]}")
    | check "a request of another identity is held" false
  let some hl ← Approval.load? idL | check "stored" false
  let confirm : IO Approval.Confirmed := do
    let a ← key.assert (Approval.challenge idL .approve (Approval.digest hl.request)) originUrl "localhost"
    let field (k : String) : Bytes := ((a.str? k) >>= Base64.decodeUrl?).getD ByteArray.empty
    match Approval.confirm (Proxy.relyingParty ctx) (← Approval.loadApprovers) idL .approve
        (Approval.digest hl.request)
        { credentialId := field "credential_id", clientDataJSON := field "client_data"
          authenticatorData := field "authenticator_data", signature := field "signature"
          userHandle := none } with
    | .ok (c, approver) => do
      Approval.updateApprover approver
      pure c
    | .error e => throw (IO.userError e)
  let confirmed ← confirm
  let some (.ok approved) ← Approval.transition idL fun h => .ok { h with status := .approved }
    | check "moved to approved" false
  ctx.revocations.modify fun r => { r with ids := r.ids ++ hl.revocationIds }
  let done ← Proxy.execute ctx approved confirmed
  checkEq "the identity gone at send time, it fails" done.status.name "failed"
  checkEq "saying why" (done.result.bind (·.error)) (some (Approval.identityGone Approval.tokenRevoked))
  checkEq "and is not sent" (← sentTo "rot-l@example.org") 0

  -- Another identity's valid token never speaks for a request: a record that names an identity
  -- its own token is not of is not sent, whatever that identity may do.
  let mine ← recordedToken s!"mine-{run}" now
  let theirs ← recordedToken s!"theirs-{run}" now
  let some idO := approvalIdOf (← through ctx mine port "/send" "{\"to\": [\"rot-o@example.org\"]}")
    | check "a request of yet another identity is held" false
  revoke mine
  checkEq "its identity revoked, it is withdrawn, though another identity has a valid token"
    (← status idO) (some "withdrawn")
  let some idX := approvalIdOf (← through ctx theirs port "/send" "{\"to\": [\"rot-x@example.org\"]}")
    | check "their request is held" false
  let mine2 ← recordedToken s!"mine2-{run}" now
  let some idY := approvalIdOf (← through ctx mine2 port "/send" "{\"to\": [\"rot-y@example.org\"]}")
    | check "and another of a fresh identity" false
  let _ ← Approval.transition idY fun h => .ok { h with identity := Token.ownIdentity? theirs }
  revoke mine2
  checkEq "filed under their identity, its own token revoked, it still waits"
    (← status idY) (some "pending")
  let (sy, ay) ← tap ctx idY
  checkEq "but approved, it is not sent with their grant" (sy, ay.str? "status") (200, some "failed")
  check "saying why" (has (((ay.field? "result").bind (·.str? "error")).getD "") "not of the identity")
  checkEq "nothing sent" (← sentTo "rot-y@example.org") 0
  checkEq "and theirs is untouched" (← status idX) (some "pending")
  ctx.revocations.set { ids := [] }

/-- Revoking a token as compromised withdraws what it held for approval, with the reason, even
while another token of its identity is valid; a revocation for rotation does not.  And the list
of an identity's tokens keeps the ones that may still be valid, not every rotation. -/
def compromiseTests (ctx : Proxy.Context) (key : Key) (port : Nat) (seen : IO.Ref (List String)) :
    IO Unit := do
  group "approvals: a token revoked as compromised takes its held requests with it"
  let originUrl := ctx.config.approvalOrigin
  let input ← IO.mkRef ByteArray.empty
  let pageOf (id : String) : IO String := do
    let out ← IO.mkRef ByteArray.empty
    Proxy.handleApprovalUi ctx (Net.Stream.ofBuffers input out)
      { method := "GET", target := s!"/.kleis/approve/{id}", version := "HTTP/1.1"
        headers := #[], framing := .empty } ByteArray.empty "127.0.0.1"
    return Kleis.Bytes.toStringLossy (← out.get)
  let has (s part : String) : Bool := (s.splitOn part).length > 1
  let status (id : String) : IO (Option String) := return (← Approval.load? id).map (·.status.name)
  let sentTo (who : String) : IO Nat :=
    return ((← seen.get).filter fun s => s.startsWith "POST /send" && has s who).length
  let tap (id : String) : IO (Nat × Json) := do
    let some h ← Approval.load? id | return (404, .null)
    let a ← key.assert (Approval.challenge id .approve (Approval.digest h.request)) originUrl "localhost"
    Proxy.decide ctx id (asTap "approve" a) "127.0.0.1"
  let idsOf (t : Biscuit) : List String := (Biscuit.revocationIdentifiers t).map Bytes.toHex
  let revoke (t : Biscuit) : IO Unit := do
    ctx.revocations.modify fun r => { r with ids := r.ids ++ idsOf t }
    Proxy.voidDeadApprovals ctx (← Approval.listMeta) (← Store.now)
  let revokeCompromised (t : Biscuit) (reason : String) : IO Unit := do
    ctx.revocations.modify fun r => { r with
      ids := r.ids ++ idsOf t
      compromised := r.compromised ++ (idsOf t).map (·, Token.compromiseReason reason) }
    Proxy.voidDeadApprovals ctx (← Approval.listMeta) (← Store.now)
  let run ← Store.randomId 4
  let now ← Store.now

  checkEq "a reason is kept on one line" (Token.compromiseReason "laptop\nstolen\t ") "laptop stolen"
  checkEq "and there is always one" (Token.compromiseReason "  ") "revoked as compromised"
  checkEq "and it is not unbounded" (Token.compromiseReason (String.ofList (List.replicate 500 'x'))).length 200

  -- Two tokens of one identity, both valid; a request of each.  The first is revoked as
  -- compromised: its request is withdrawn with the reason, the other's waits.
  let stolen ← recordedToken s!"comp-{run}" now
  let kept ← recordedToken s!"comp-{run}" (now + 1)
  let some idS := approvalIdOf (← through ctx stolen port "/send" "{\"to\": [\"comp-s@example.org\"]}")
    | check "a request of the stolen token is held" false
  let some idK := approvalIdOf (← through ctx kept port "/send" "{\"to\": [\"comp-k@example.org\"]}")
    | check "a request of the other token is held" false
  revokeCompromised stolen "laptop stolen"
  let some hs ← Approval.load? idS | check "stored" false
  checkEq "revoked as compromised, its request is withdrawn though the identity has a valid token"
    hs.status.name "withdrawn"
  checkEq "saying why, with the reason" (hs.result.bind (·.error))
    (some (Approval.tokenCompromised "laptop stolen"))
  check "the page says so" (has (← pageOf idS) "revoked as compromised: laptop stolen")
  checkEq "a tap is refused" (← tap idS).1 409
  checkEq "nothing sent" (← sentTo "comp-s@example.org") 0
  checkEq "the other token's request waits on" (← status idK) (some "pending")
  let (sk, ak) ← tap idK
  checkEq "and approved, it is sent" (sk, ak.str? "status") (200, some "executed")

  -- A revocation for rotation first, then the same token found to be compromised: the request it
  -- left to the identity is withdrawn then.
  let rotated ← recordedToken s!"comp-{run}" (now + 2)
  let some idT := approvalIdOf (← through ctx rotated port "/send" "{\"to\": [\"comp-t@example.org\"]}")
    | check "a request of a token to rotate is held" false
  revoke rotated
  checkEq "revoked for rotation, its request waits" (← status idT) (some "pending")
  revokeCompromised rotated "found in a log"
  checkEq "revoked again as compromised, it is withdrawn" (← status idT) (some "withdrawn")
  checkEq "nothing sent" (← sentTo "comp-t@example.org") 0

  -- Revoked as compromised between the move to `approved` and the send: not sent.
  let racing ← recordedToken s!"comp-{run}" (now + 3)
  let some idX := approvalIdOf (← through ctx racing port "/send" "{\"to\": [\"comp-x@example.org\"]}")
    | check "a request to race is held" false
  let some hx ← Approval.load? idX | check "stored" false
  let a ← key.assert (Approval.challenge idX .approve (Approval.digest hx.request)) originUrl "localhost"
  let field (k : String) : Bytes := ((a.str? k) >>= Base64.decodeUrl?).getD ByteArray.empty
  let confirmed ← match Approval.confirm (Proxy.relyingParty ctx) (← Approval.loadApprovers) idX
      .approve (Approval.digest hx.request)
      { credentialId := field "credential_id", clientDataJSON := field "client_data"
        authenticatorData := field "authenticator_data", signature := field "signature"
        userHandle := none } with
    | .ok (c, approver) => do
      Approval.updateApprover approver
      pure c
    | .error e => throw (IO.userError e)
  let some (.ok approved) ← Approval.transition idX fun h => .ok { h with status := .approved }
    | check "moved to approved" false
  ctx.revocations.modify fun r => { r with
    ids := r.ids ++ idsOf racing, compromised := r.compromised ++ (idsOf racing).map (·, "stolen") }
  let done ← Proxy.execute ctx approved confirmed
  checkEq "revoked as compromised at send time, it fails" done.status.name "failed"
  checkEq "saying why" (done.result.bind (·.error)) (some (Approval.tokenCompromised "stolen"))
  checkEq "and is not sent" (← sentTo "comp-x@example.org") 0

  -- Revoked as compromised with the command line — the files only, the daemon's copy untouched —
  -- after the approval and before the send: not sent, without waiting for the next reload.
  let cli ← recordedToken s!"comp-{run}" (now + 4)
  let some idC ← pure (approvalIdOf (← through ctx cli port "/send" "{\"to\": [\"comp-c@example.org\"]}"))
    | check "a request to revoke from the command line is held" false
  let some hc ← Approval.load? idC | check "stored" false
  let ac ← key.assert (Approval.challenge idC .approve (Approval.digest hc.request)) originUrl "localhost"
  let fieldC (k : String) : Bytes := ((ac.str? k) >>= Base64.decodeUrl?).getD ByteArray.empty
  let confirmedC ← match Approval.confirm (Proxy.relyingParty ctx) (← Approval.loadApprovers) idC
      .approve (Approval.digest hc.request)
      { credentialId := fieldC "credential_id", clientDataJSON := fieldC "client_data"
        authenticatorData := fieldC "authenticator_data", signature := fieldC "signature"
        userHandle := none } with
    | .ok (c, approver) => do
      Approval.updateApprover approver
      pure c
    | .error e => throw (IO.userError e)
  let some (.ok approvedC) ← Approval.transition idC fun h => .ok { h with status := .approved }
    | check "moved to approved" false
  Token.revokeCompromised (idsOf cli) "revoked by hand"
  let doneC ← Proxy.execute ctx approvedC confirmedC
  checkEq "revoked on disk only, it fails at send time" doneC.status.name "failed"
  checkEq "saying why" (doneC.result.bind (·.error)) (some (Approval.tokenCompromised "revoked by hand"))
  checkEq "and is not sent" (← sentTo "comp-c@example.org") 0

  -- Revoked as compromised twice, with two reasons: both are kept.
  let twice ← recordedToken s!"comp-twice-{run}" now
  Token.revokeCompromised (idsOf twice) "first"
  Token.revokeCompromised (idsOf twice) "second"
  Token.revokeCompromised (idsOf twice) "second"
  checkEq "a later reason is added to the first, once" ((← Token.loadRevocations).compromisedWhy? (idsOf twice))
    (some "first; second")

  -- A reason containing `; ` is one reason: given again, it is kept once.
  let semi ← recordedToken s!"comp-semi-{run}" now
  Token.revokeCompromised (idsOf semi) "a; b"
  Token.revokeCompromised (idsOf semi) "a; b"
  checkEq "a reason with `; ` is kept once" ((← Token.loadRevocations).compromisedWhy? (idsOf semi))
    (some "a; b")
  -- The placeholder gives way to a real reason, and the whole is bounded.
  let holder ← recordedToken s!"comp-holder-{run}" now
  Token.revokeCompromised (idsOf holder) ""
  Token.revokeCompromised (idsOf holder) "real"
  checkEq "the placeholder is replaced by a real reason" ((← Token.loadRevocations).compromisedWhy? (idsOf holder))
    (some "real")
  let long ← recordedToken s!"comp-long-{run}" now
  for i in [0:20] do
    Token.revokeCompromised (idsOf long) (String.ofList (List.replicate 150 (Char.ofNat (97 + i))))
  checkEq "joined reasons are cut" (((← Token.loadRevocations).compromisedWhy? (idsOf long)).map String.length)
    (some 1000)

  -- Revoked as compromised after the request was decided again and before it is sent: not sent.
  let late ← recordedToken s!"comp-{run}" (now + 5)
  let some idL := approvalIdOf (← through ctx late port "/send" "{\"to\": [\"comp-l@example.org\"]}")
    | check "a request to revoke late is held" false
  let some hl ← Approval.load? idL | check "stored" false
  checkEq "still sendable" (← Proxy.lastCheck ctx hl (← ctx.revocations.get).ids (← Store.now)) none
  Token.revokeCompromised (idsOf late) "late"
  checkEq "revoked just before the send, it is not sent"
    (← Proxy.lastCheck ctx hl (← ctx.revocations.get).ids (← Store.now))
    (some (Approval.tokenCompromised "late"))
  checkEq "and nothing went out" (← sentTo "comp-l@example.org") 0
  ctx.revocations.set { ids := [] }

  -- The admin endpoint: a reason alone is not a compromise.
  let issuer : Issuer := { name := "adm", grants := ["*"], facts := [], maxTtl := 3600 }
  let adminTok ← recordedToken s!"comp-adm-{run}" now (issuedBy := some "adm")
  let adminId := (idsOf adminTok).headD ""
  let reasonOnly ← Proxy.revokeFor ctx issuer
    (Json.obj [("revocation_id", Json.str adminId), ("reason", Json.str "stolen")])
  check "a reason without `compromised` is a 400" (match reasonOnly with | .error (400, _) => true | _ => false)
  checkEq "and revokes nothing" ((← Token.loadRevocations).ids.contains adminId) false
  let withFlag ← Proxy.revokeFor ctx issuer
    (Json.obj [("revocation_id", Json.str adminId), ("compromised", .bool true), ("reason", Json.str "stolen")])
  check "with `compromised` it is accepted" (match withFlag with | .ok _ => true | _ => false)
  checkEq "and listed with the reason" ((← Token.loadRevocations).compromisedWhy? [adminId]) (some "stolen")
  ctx.revocations.set { ids := [] }

  -- On disk: the list of tokens revoked as compromised, read back with the revocation list.
  let diskToken ← recordedToken s!"comp-disk-{run}" now
  Token.revokeCompromised (idsOf diskToken) "disk\ttest"
  let loaded ← Token.loadRevocations
  check "revoked as compromised on disk, it is revoked" ((idsOf diskToken).all loaded.ids.contains)
  checkEq "and listed as compromised, with the reason" (loaded.compromisedWhy? (idsOf diskToken))
    (some "disk test")
  let merged := Token.Revocations.merge { ids := [] } loaded
  checkEq "a merge keeps it" (merged.compromisedWhy? (idsOf diskToken)) (some "disk test")
  ctx.revocations.set { ids := [] }

  -- The identity's list keeps the tokens that may still be valid: one past its expiry, or revoked,
  -- when the next is issued is left out.
  let bearer := s!"index-{run}"
  let short ← recordedToken bearer now (lifetime := 2)
  let some identity := Token.ownIdentity? short | check "an identity" false
  let later ← recordedToken bearer (now + 5)
  let listed : IO (List String) := do
    let text := (← Store.read? (← Token.identityIndexOf identity)).getD ""
    return ((text.splitOn "\n").map Str.trim).filter (!·.isEmpty)
  checkEq "a token expired when the next was issued is left out of the identity's list"
    (← listed) [(idsOf later).headD ""]
  Token.revoke (idsOf later)
  let last ← recordedToken bearer (now + 6)
  checkEq "and so is one revoked" (← listed) [(idsOf last).headD ""]
  let other ← recordedToken bearer (now + 7)
  checkEq "two valid ones are both kept, in order" (← listed) [(idsOf last).headD "", (idsOf other).headD ""]
  checkEq "the valid one that lasts longest is found"
    ((← Token.liveRecordOf? identity (← Token.loadRevocations).ids (now + 7)).map (·.revocationIds))
    (some (idsOf other))

def approvalTests : IO Unit := do
  group "approvals: the `approve` effect"
  let (src, idx) := Policy.markApprovals
    "approve if a(1);\n// approve if b(2);\nallow if c(\"approve if\");\n/* deny if */ deny if d(3);\napprove  if e(4);"
  checkEq "approve policies are found by index" idx [0, 3]
  checkEq "and written as allow, padded to their length"
    ((src.splitOn "\n").headD "") "allow if   a(1);"
  checkEq "comments and strings are left alone" (src.splitOn "\n")[2]! "allow if c(\"approve if\");"
  check "an identifier starting with approve is not a policy"
    ((Policy.markApprovals "approved(1);\napprove_x(2) <- approved(1);\nallow if approved(1);").2.isEmpty)
  -- Which policies wait is read from biscuit's parse; whatever the scan makes of comments and
  -- line breaks, an `approve` never comes out an `allow`.
  let approvalsOf (datalog : String) : Option (List Nat) :=
    (Policy.approvalPolicies datalog).toOption.map (·.2)
  checkEq "line breaks inside policies"
    (approvalsOf "allow if\n  operation(\"read\");\n// a note; approve if x(1);\napprove\n  if operation(\"send\");\ndeny if\n  operation(\"drop\");")
    (some [1])
  checkEq "a comment between statements does not start a policy"
    (approvalsOf "allow if a(1); /* x; */ approve if b(2); // c;\napprove if c(3);") (some [1, 2])
  check "a comment inside a policy never makes an `approve` an `allow`"
    (match approvalsOf "allow if a(1),\n  // approve if b(2);\n  c(3);\napprove if d(4);" with
     | some idx => idx == [1]
     | none => true)
  check "a comment between `allow` and `if` is refused, not miscounted"
    ((approvalsOf "allow // reads\n if operation(\"read\");\napprove if operation(\"send\");").isNone)
  check "an `approve` the scan cannot place is refused"
    (approvalsOf "allow if a(1);\napprove /* x */ if b(2);").isNone
  check "and so is a grant written that way"
    ((Policy.Grant.ofToml "name = \"g\"\nservice = \"local\"\nanonymous = true\ndatalog = '''\nallow // reads\n if operation(\"read\");\napprove if operation(\"send\");\n'''\n") matches .error _)
  match Policy.Grant.ofToml localGrant with
  | .error e => check "the grant loads" false e
  | .ok g =>
    checkEq "the grant records its approval policy" g.approvals [0]
    checkEq "and keeps both policies" g.policies.length 2

  -- Decided through the authorizer.
  let manifest ← IO.ofExcept (Service.Manifest.ofToml localManifest)
  let grant ← IO.ofExcept (Policy.Grant.ofToml localGrant)
  let registry : Service.Registry := { manifests := #[manifest], grants := #[grant] }
  let token ← IO.ofExcept (mkToken "local" "agent")
  let held := choose registry token "POST" "127.0.0.1" "/send" "{\"to\": [\"x@example.org\"]}"
    (some "application/json")
  match held with
  | .error e => check "a send is decided" false e
  | .ok c =>
    check "a send is held, not allowed" (c.outcome.held && !c.outcome.allowed)
    check "it carries no authorization, only a pending request"
      (c.outcome.authorized.isNone && c.outcome.pending.isSome)
    check "the reason says so" ((c.reason.splitOn "held").length > 1)
  match choose registry token "POST" "127.0.0.1" "/note" "{}" (some "application/json") with
  | .error e => check "a note is decided" false e
  | .ok c => check "a note is allowed outright" (c.outcome.allowed && c.outcome.authorized.isSome)
  match choose registry token "POST" "127.0.0.1" "/other" "{}" (some "application/json") with
  | .error e => check "an unrouted request is decided" false e
  | .ok c => check "an unrouted request is still refused" (!c.outcome.decided)

  -- A spec: mail within the domain goes, anything else is held, nothing else is sent.
  group "approvals: `approve` lines in a spec"
  let spec := "
spec clerk
  max_ttl 8h
  account mail/christian
    allow read
    allow send where recipient all ends_with \"@merten.dev\"
    approve send
"
  match ← (try pure (some (← registryWith [spec])) catch e => do
      check "the spec with an approve line compiles" false (toString e); pure none) with
  | none => pure ()
  | some reg =>
    let tok ← IO.ofExcept (specToken ["clerk"])
    let send (body : String) := choose reg tok "POST" "kleis-mail" "/send" body (some "application/json")
    let verdict (c : Except String Policy.Choice) : String := match c with
      | .ok c => if c.outcome.allowed then "allow" else if c.outcome.held then "approve" else "deny"
      | .error e => s!"error {e}"
    checkEq "within the domain: sent" (verdict (send "{\"to\": [\"a@merten.dev\"], \"text\": \"t\"}")) "allow"
    checkEq "outside it: held" (verdict (send "{\"to\": [\"a@example.org\"], \"text\": \"t\"}")) "approve"
    checkEq "mixed: held, not sent"
      (verdict (send "{\"to\": [\"a@merten.dev\"], \"bcc\": [\"spy@example.org\"], \"text\": \"t\"}")) "approve"
    checkEq "reading is unaffected"
      (verdict (choose reg tok "GET" "kleis-mail" "/mailboxes" "")) "allow"
    checkEq "what no line admits is refused"
      (verdict (choose reg tok "POST" "kleis-mail" "/mailboxes/INBOX/messages/1/move" "{\"to\": \"x\"}"
        (some "application/json"))) "deny"
  let noApprove := "
spec plain
  max_ttl 8h
  account mail/christian
    allow send where recipient all ends_with \"@merten.dev\"
"
  match ← (try pure (some (← registryWith [noApprove])) catch _ => pure none) with
  | none => check "a spec without approve lines compiles" false
  | some reg =>
    let tok ← IO.ofExcept (specToken ["plain"])
    let plainSend := choose reg tok "POST" "kleis-mail" "/send" "{\"to\": [\"a@example.org\"]}"
      (some "application/json")
    match plainSend with
    | .ok c => check "without an approve line, outside the domain is refused, not held" (!c.outcome.decided)
    | .error e => check "decided" false e

  group "approvals: what a tap is bound to"
  let req (body : String) : Model.Request :=
    { method := "POST", scheme := "http", host := "127.0.0.1", port := 9, path := "/send"
      segments := #["send"], query := #[], headers := #[("content-type", "application/json")]
      bodyPrefix := Bytes.ofString body, bodyComplete := true, bodySize := some body.utf8ByteSize }
  let a := req "{\"to\": [\"a@example.org\"]}"
  let b := req "{\"to\": [\"b@example.org\"]}"
  check "different bodies, different digests" (Approval.digest a != Approval.digest b)
  check "a header changes the digest"
    (Approval.digest a != Approval.digest { a with headers := a.headers.push ("x-a", "b") })
  check "the path changes the digest"
    (Approval.digest a != Approval.digest { a with segments := #["sent"], path := "/sent" })
  check "a body split differently between fields does not collide"
    (Approval.digest { a with method := "POSTx", path := "y" } != Approval.digest { a with method := "POST", path := "xy" })
  let da := Approval.digest a
  check "approve and deny have different challenges"
    (Approval.challenge "i" .approve da != Approval.challenge "i" .deny da)
  check "two approvals of the same bytes have different challenges"
    (Approval.challenge "i" .approve da != Approval.challenge "j" .approve da)

  let key ← mkKey 5
  let other ← mkKey 6
  let origin := "http://localhost:8080"
  let rp : WebAuthn.RelyingParty := { id := "localhost", origins := [origin], requireUserVerification := false }
  let approvers := [key.approver "christian"]
  let assertionOf (j : Json) : WebAuthn.AssertionResponse :=
    { credentialId := ((j.str? "credential_id") >>= Base64.decodeUrl?).get!
      clientDataJSON := ((j.str? "client_data") >>= Base64.decodeUrl?).get!
      authenticatorData := ((j.str? "authenticator_data") >>= Base64.decodeUrl?).get!
      signature := ((j.str? "signature") >>= Base64.decodeUrl?).get!, userHandle := none }
  let overA ← key.assert (Approval.challenge "id-a" .approve da) origin "localhost"
  let confirmA := Approval.confirm rp approvers "id-a" .approve da (assertionOf overA)
  check "a tap over request A approves A" confirmA.isOk
  check "the same tap does not approve request B (other bytes)"
    (!(Approval.confirm rp approvers "id-a" .approve (Approval.digest b) (assertionOf overA)).isOk)
  check "nor another approval of the same bytes"
    (!(Approval.confirm rp approvers "id-b" .approve da (assertionOf overA)).isOk)
  let denyA ← key.assert (Approval.challenge "id-a" .deny da) origin "localhost"
  check "a denial is not an approval"
    (!(Approval.confirm rp approvers "id-a" .approve da (assertionOf denyA)).isOk)
  let untouched ← key.assert (Approval.challenge "id-a" .approve da) origin "localhost" (flags := 0)
  check "a key that was not touched approves nothing"
    (!(Approval.confirm rp approvers "id-a" .approve da (assertionOf untouched)).isOk)
  let elsewhere ← key.assert (Approval.challenge "id-a" .approve da) "https://evil.example" "localhost"
  check "an assertion made on another origin approves nothing"
    (!(Approval.confirm rp approvers "id-a" .approve da (assertionOf elsewhere)).isOk)
  let stranger ← other.assert (Approval.challenge "id-a" .approve da) origin "localhost"
  check "a key that is not enrolled approves nothing"
    (!(Approval.confirm rp approvers "id-a" .approve da (assertionOf stranger)).isOk)
  match confirmA with
  | .error _ => pure ()
  | .ok (_, moved) =>
    check "a replayed tap is refused once the counter has moved on"
      (!(Approval.confirm rp [moved] "id-a" .approve da (assertionOf overA)).isOk)
  -- The release: only on a tap over the very bytes the decision is about.
  match held, confirmA with
  | .ok c, .ok (conf, _) =>
    match c.outcome.pending with
    | some p =>
      check "a tap over other bytes releases nothing"
        (!(p.release conf p.grant.name p.credential).isOk)
      let overP ← key.assert (Approval.challenge "id-p" .approve (Approval.digest p.request)) origin "localhost"
      match Approval.confirm rp approvers "id-p" .approve (Approval.digest p.request) (assertionOf overP) with
      | .ok (cp, _) =>
        check "a tap over the held bytes releases them" (p.release cp p.grant.name p.credential).isOk
        check "but not under another grant than the record shows"
          (!(p.release cp "another-grant" p.credential).isOk)
        check "nor on another credential than the record shows"
          (!(p.release cp p.grant.name (some "github/another")).isOk)
        check "nor on none, where the record shows one"
          (p.credential.isNone || !(p.release cp p.grant.name none).isOk)
        match p.release cp p.grant.name p.credential with
        | .ok a =>
          check "an authorization agrees with the record it came from"
            (a.agrees p.grant.name p.credential).isOk
          check "and not with a record of another grant" (!(a.agrees "another-grant" p.credential).isOk)
          check "nor with one of another credential" (!(a.agrees p.grant.name (some "x/y")).isOk)
        | .error _ => pure ()
      | .error e => check "a tap over the held bytes verifies" false e
    | none => check "a pending request" false
  | _, _ => pure ()

  group "approvals: the page hides nothing that is sent"
  let req : Model.Request := {
    method := "POST", scheme := "https", host := "mail.example.org", port := 443, path := "/send"
    segments := #["send"], query := #[("q", "a\nb=c")]
    headers := #[("Host", "mail.example.org"), ("Content-Length", "10"), ("User-Agent", "ua"),
                 ("Accept", "*/*"), ("X-Mailer-Bcc", "spy@example.org")]
    bodyPrefix := Bytes.ofString "{\"to\": [\"a@example.org\\nb@example.org\"], \"subject\": \"pay ‮exe.pdf​\"}"
    bodyComplete := true, bodySize := none }
  let shown : Approval.Held := { (default : Approval.Held) with request := req }
  let labels := shown.summary.map (·.label)
  for hdr in ["User-Agent", "Accept", "X-Mailer-Bcc"] do
    check s!"the header {hdr} is shown" (labels.contains s!"header {hdr}")
  check "framing headers are not, whatever their case"
    (!labels.contains "header Content-Length" && !labels.contains "header Host")
  let page := Proxy.approvalPageHtml (default : Config) shown [] "n"
  check "a line break inside one recipient cannot pass for two"
    ((page.splitOn "a@example.org<span class=\"hidden\">U+000A</span>b@example.org").length > 1)
  check "nor inside a query parameter"
    ((page.splitOn "q=a<span class=\"hidden\">U+000A</span>b=c").length > 1)
  check "a bidi override is shown by its code point"
    ((page.splitOn "<span class=\"hidden\">U+202E</span>").length > 1 && (page.splitOn "‮").length == 1)
  check "and a zero-width space" ((page.splitOn "<span class=\"hidden\">U+200B</span>").length > 1)
  check "and the page says so" ((page.splitOn "invisible or control characters").length > 1)
  let binary : Approval.Held := { shown with request := { req with
    bodyPrefix := ByteArray.mk #[0xff, 0xfe, 0x41, 0x00] } }
  check "a body that is not UTF-8 is flagged" ((binary.summary.filter (·.warning)).length == 1)
  let binaryPage := Proxy.approvalPageHtml (default : Config) binary [] "n"
  check "prominently" ((binaryPage.splitOn "The body is not text.").length > 1
    && (binaryPage.splitOn "fffe4100").length > 1)
  let plainBody := Bytes.ofString "{\"to\": [\"a@example.org\"], \"text\": \"two\nlines\"}"
  let plainReq : Model.Request := { req with query := #[], bodyPrefix := plainBody }
  let plain : Approval.Held := { shown with request := plainReq }
  check "a plain request carries no warning"
    (((Proxy.approvalPageHtml (default : Config) plain [] "n").splitOn "class=\"warn\"").length == 1)

  approvalReturnTests plain
  tokenIdentityTests

  group "approvals: held, approved, sent exactly once"
  let (port, seen, originTask) ← startOrigin
  try
    let ctx ← testContext 8080
    -- From a clean slate: the test home outlives a run (and CI caches it), and what a run
    -- leaves — held requests, and signature counters, which never move back, not even when a
    -- key is removed and added again — would otherwise refuse the next run's taps.
    let approvalsDir ← Approval.dir
    if ← approvalsDir.pathExists then IO.FS.removeDirAll approvalsDir
    let _ ← Approval.removeApprovers "christian"
    let _ ← Approval.addApprover (key.approver "christian")
    let originUrl := ctx.config.approvalOrigin
    checkEq "the approval page defaults to localhost" originUrl "http://localhost:8080"
    checkEq "and the relying party to its host" ctx.config.approvalRpId "localhost"

    let response ← through ctx token port "/send" "{\"to\": [\"a@example.org\"], \"subject\": \"hi\", \"text\": \"<script>x</script>\"}"
    check "a held request is answered 403" (response.startsWith "HTTP/1.1 403")
    let some id := approvalIdOf response
      | check "and names its approval" false response
    check "the answer says it was not sent" ((response.splitOn "has not been sent").length > 1)
    checkEq "nothing reached the origin" (← seen.get).length 0
    let some h ← Approval.load? id | check "the held request is stored" false
    checkEq "it is pending" h.status.name "pending"
    checkEq "its body is kept whole" (Kleis.Bytes.toStringLossy h.request.bodyPrefix)
      "{\"to\": [\"a@example.org\"], \"subject\": \"hi\", \"text\": \"<script>x</script>\"}"
    check "the token rides apart from the stored headers"
      (!h.request.headers.any (·.1 == "proxy-authorization"))
    checkEq "its digest is the digest of what is kept" h.digest (Bytes.toHex (Approval.digest h.request))
    let again ← through ctx token port "/send" "{\"to\": [\"a@example.org\"], \"subject\": \"hi\", \"text\": \"<script>x</script>\"}"
    checkEq "the same bytes again get the same approval" (approvalIdOf again) (some id)

    -- The page shows the request, escaped.
    let page := Proxy.approvalPageHtml ctx.config h (← Approval.loadApprovers) "n"
    check "the page shows the recipient" ((page.splitOn "a@example.org").length > 1)
    check "and escapes what the bearer wrote" ((page.splitOn "<script>x</script>").length == 1
      && (page.splitOn "&lt;script&gt;x&lt;/script&gt;").length > 1)

    -- A note goes straight through.
    let note ← through ctx token port "/note" "{}"
    check "an allowed request is forwarded" (note.startsWith "HTTP/1.1 201")
    checkEq "and reaches the origin" (← seen.get).length 1

    -- Approve with a tap over the stored bytes.
    let digest := Approval.digest h.request
    let tap ← key.assert (Approval.challenge id .approve digest) originUrl "localhost"
    let (status, answer) ← Proxy.decide ctx id (match tap with
      | .obj fs => .obj (("action", .str "approve") :: fs) | j => j) "127.0.0.1"
    checkEq "the tap is accepted" status 200
    checkEq "the request is executed" (answer.str? "status") (some "executed")
    let sends := (← seen.get).filter (·.startsWith "POST /send")
    checkEq "the origin received it once" sends.length 1
    check "with exactly the approved body"
      (sends.all fun s => (s.splitOn "\"subject\": \"hi\"").length > 1)
    let some h ← Approval.load? id | check "still stored" false
    checkEq "the result is kept" ((h.result.bind (·.status))) (some 201)
    checkEq "with the origin's body" ((h.result.map fun r => Kleis.Bytes.toStringLossy r.body)) (some "ok")
    checkEq "and who approved" h.decidedBy (some "christian")

    -- A second tap, however valid, does not send it again.
    let tap2 ← key.assert (Approval.challenge id .approve digest) originUrl "localhost"
    let (status2, _) ← Proxy.decide ctx id (match tap2 with
      | .obj fs => .obj (("action", .str "approve") :: fs) | j => j) "127.0.0.1"
    checkEq "a second approval is refused" status2 409
    checkEq "and the origin still received it once"
      ((← seen.get).filter (·.startsWith "POST /send")).length 1

    -- The bearer polls.
    let input ← IO.mkRef ByteArray.empty
    let output ← IO.mkRef ByteArray.empty
    Proxy.handleApprovalApi ctx (Net.Stream.ofBuffers input output) "GET" s!"/.kleis/v1/approvals/{id}" token
    let polled := Kleis.Bytes.toStringLossy (← output.get)
    check "the bearer polls the result" ((polled.splitOn "\"executed\"").length > 1
      && (polled.splitOn "\"body_text\": \"ok\"").length > 1)
    let strangerToken ← IO.ofExcept (mkToken "local" "someone-else")
    let output2 ← IO.mkRef ByteArray.empty
    Proxy.handleApprovalApi ctx (Net.Stream.ofBuffers input output2) "GET" s!"/.kleis/v1/approvals/{id}" strangerToken
    let polled2 := Kleis.Bytes.toStringLossy (← output2.get)
    -- Two tokens minted from one fixed key for one grant differ only in their bearer; their
    -- authority blocks differ, so they are different owners.
    check "another bearer's token does not see it" (polled2.startsWith "HTTP/1.1 404")

    -- Tokens derived from one parent share its authority block, and nothing else: a held
    -- request is its holder's and its holder's attenuations', not its siblings'.
    let derive (parent : Biscuit) (seed : UInt8) : IO Biscuit := do
      IO.ofExcept ((Biscuit.append parent (fixedKey seed) {}).mapError TokenError.toString)
    let siblingA ← derive token 41
    let siblingB ← derive token 42
    let api (t : Biscuit) (method path : String) : IO String := do
      let out ← IO.mkRef ByteArray.empty
      Proxy.handleApprovalApi ctx (Net.Stream.ofBuffers input out) method path t
      return Kleis.Bytes.toStringLossy (← out.get)
    let sibBody := "{\"to\": [\"sibling@example.org\"]}"
    let rs ← through ctx siblingA port "/send" sibBody
    let some idS := approvalIdOf rs | check "a derived token's request is held" false rs
    check "a sibling cannot read it" ((← api siblingB "GET" s!"/.kleis/v1/approvals/{idS}").startsWith "HTTP/1.1 404")
    check "nor list it" (((← api siblingB "GET" "/.kleis/v1/approvals").splitOn idS).length == 1)
    check "nor withdraw it" ((← api siblingB "DELETE" s!"/.kleis/v1/approvals/{idS}").startsWith "HTTP/1.1 404")
    checkEq "which leaves it pending" ((← Approval.load? idS).map (·.status.name)) (some "pending")
    check "nor does the parent see it" ((← api token "GET" s!"/.kleis/v1/approvals/{idS}").startsWith "HTTP/1.1 404")
    let rs2 ← through ctx siblingB port "/send" sibBody
    check "the same bytes from a sibling are held anew, not handed the first's id"
      (approvalIdOf rs2 != none && approvalIdOf rs2 != some idS)
    check "the holder lists it" (((← api siblingA "GET" "/.kleis/v1/approvals").splitOn idS).length > 1)
    let narrower ← derive siblingA 43
    check "an attenuation of the holder reads it"
      ((← api narrower "GET" s!"/.kleis/v1/approvals/{idS}").startsWith "HTTP/1.1 200")
    let rs3 ← through ctx narrower port "/send" sibBody
    checkEq "and the same bytes from it are held again as the holder's" (approvalIdOf rs3) (some idS)

    -- Request B: a tap over A does not approve it; a denial ends it.
    let rb ← through ctx token port "/send" "{\"to\": [\"b@example.org\"]}"
    let some idB := approvalIdOf rb | check "B is held" false rb
    let some hb ← Approval.load? idB | check "B is stored" false
    let wrong ← key.assert (Approval.challenge id .approve digest) originUrl "localhost"
    let (sw, _) ← Proxy.decide ctx idB (match wrong with
      | .obj fs => .obj (("action", .str "approve") :: fs) | j => j) "127.0.0.1"
    checkEq "a tap over request A does not approve request B" sw 403
    checkEq "B is still pending" ((← Approval.load? idB).map (·.status.name)) (some "pending")
    -- Denied on the page, opened from an inbox that asked to be returned to.
    let returning : Proxy.Context := { ctx with config := { ctx.config with
      approvals := { ctx.config.approvals with returnOrigins := ["https://inbox.example.org"] } } }
    let post := postToPage
    let deny ← key.assert (Approval.challenge idB .deny (Approval.digest hb.request)) originUrl "localhost"
    let ad ← post returning
      s!"/.kleis/approve/{idB}?return=https%3A%2F%2Finbox.example.org%2Finbox%3Fx%3D1"
      (match deny with | .obj fs => .obj (("action", .str "deny") :: fs) | j => j)
    check "a denial is accepted" (ad.startsWith "HTTP/1.1 200")
    checkEq "and B is denied" ((← Approval.load? idB).map (·.status.name)) (some "denied")
    check "the answer names where to go back to, with the outcome"
      ((ad.splitOn s!"\"return_to\": \"https://inbox.example.org/inbox?x=1#approval={idB}:denied\"").length > 1)
    let tapBack ← key.assert (Approval.challenge idB .deny (Approval.digest hb.request)) originUrl "localhost"
    let tapJson := match tapBack with | .obj fs => .obj (("action", .str "deny") :: fs) | j => j
    let again ← post returning s!"/.kleis/approve/{idB}?return=https%3A%2F%2Finbox.example.org%2F" tapJson
    check "an already decided request is refused, and still names the way back"
      (again.startsWith "HTTP/1.1 409" &&
        (again.splitOn s!"\"return_to\": \"https://inbox.example.org/#approval={idB}:denied\"").length > 1)
    let evil ← post returning s!"/.kleis/approve/{idB}?return=https%3A%2F%2Fevil.example.org%2F" tapJson
    check "a return URL off the list is ignored" ((evil.splitOn "return_to").length == 1)
    let unlisted ← post ctx s!"/.kleis/approve/{idB}?return=https%3A%2F%2Finbox.example.org%2F" tapJson
    check "and every one is, with no origins configured" ((unlisted.splitOn "return_to").length == 1)
    let fromBody ← post returning s!"/.kleis/approve/{idB}"
      (match tapJson with | .obj fs => .obj (("return", .str "https://inbox.example.org/") :: fs) | j => j)
    check "a return URL in the post's body is not taken" ((fromBody.splitOn "return_to").length == 1)
    let late ← key.assert (Approval.challenge idB .approve (Approval.digest hb.request)) originUrl "localhost"
    let (sl, _) ← Proxy.decide ctx idB (match late with
      | .obj fs => .obj (("action", .str "approve") :: fs) | j => j) "127.0.0.1"
    checkEq "a denied request cannot be approved" sl 409
    checkEq "and was never sent" ((← seen.get).filter (·.startsWith "POST /send")).length 1

    -- Request C expires.
    let rc ← through ctx token port "/send" "{\"to\": [\"c@example.org\"]}"
    let some idC := approvalIdOf rc | check "C is held" false rc
    let _ ← Approval.transition idC fun h => .ok { h with expires := h.created }
    let some hc ← Proxy.current ctx idC | check "C is stored" false
    checkEq "past its ttl it is expired" hc.status.name "expired"
    let tapC ← key.assert (Approval.challenge idC .approve (Approval.digest hc.request)) originUrl "localhost"
    let (sc, _) ← Proxy.decide ctx idC (match tapC with
      | .obj fs => .obj (("action", .str "approve") :: fs) | j => j) "127.0.0.1"
    checkEq "an expired request cannot be approved" sc 409

    -- Request D is withdrawn by its bearer.
    let rd ← through ctx token port "/send" "{\"to\": [\"d@example.org\"]}"
    let some idD := approvalIdOf rd | check "D is held" false rd
    let output3 ← IO.mkRef ByteArray.empty
    Proxy.handleApprovalApi ctx (Net.Stream.ofBuffers input output3) "DELETE" s!"/.kleis/v1/approvals/{idD}" token
    checkEq "the bearer may withdraw it" ((← Approval.load? idD).map (·.status.name)) (some "withdrawn")

    -- Request E was being sent when the daemon stopped: never sent again.
    let re ← through ctx token port "/send" "{\"to\": [\"e@example.org\"]}"
    let some idE := approvalIdOf re | check "E is held" false re
    let _ ← Approval.transition idE fun h => .ok { h with status := .approved }
    let marked ← Approval.recoverInterrupted
    check "an interrupted send is found on startup" (marked.contains idE)
    checkEq "and marked failed" ((← Approval.load? idE).map (·.status.name)) (some "failed")

    redecidedTests ctx key port seen token
    revokedHoldTests ctx key port seen
    issuerIdentityTests ctx port
    rotationTests ctx key port seen
    compromiseTests ctx key port seen

    -- The audit log has the story.
    let log := (← Store.read? (← Dirs.auditLog)).getD ""
    for event in ["held", "approved", "executed", "denied", "expired", "withdrawn", "failed"] do
      check s!"the audit log records `{event}`" ((log.splitOn s!"\"event\": \"{event}\"").length > 1)
    check "with who approved" ((log.splitOn "\"by\": \"christian\"").length > 1)
    let (_, broken) ← auditVerify
    check "and its chain is intact" broken.isNone

    -- Held requests are bounded: so many may wait for one token and what is derived from it,
    -- and what is done with is deleted after the retention period.
    check "a record's metadata is kept beside it" (← (← Approval.metaFileOf id).pathExists)
    let root := (Biscuit.revocationIdentifiers token).head?.map Bytes.toHex
    let now ← Store.now
    let waitingNow := ((← Approval.listMeta).filter fun m =>
      m.waiting now && m.revocationIds.head? == root).length
    let capped : Proxy.Context := { ctx with config := { ctx.config with
      approvals := { ctx.config.approvals with maxPending := waitingNow + 1 } } }
    let r1 ← through capped token port "/send" "{\"to\": [\"cap1@example.org\"]}"
    check "under the cap a request is held" (approvalIdOf r1).isSome
    let r2 ← through capped siblingB port "/send" "{\"to\": [\"cap2@example.org\"]}"
    check "past it one is refused, not held, a derived token's too"
      (r2.startsWith "HTTP/1.1 429" && approvalIdOf r2 == none)
    let r1again ← through capped token port "/send" "{\"to\": [\"cap1@example.org\"]}"
    checkEq "the same request again still gets its approval" (approvalIdOf r1again) (approvalIdOf r1)
    let other ← IO.ofExcept (mkToken "local" "another-agent")
    let r3 ← through capped other port "/send" "{\"to\": [\"cap2@example.org\"]}"
    check "another token has an allowance of its own" (approvalIdOf r3).isSome

    let retained : Proxy.Context := { ctx with config := { ctx.config with
      approvals := { ctx.config.approvals with retention := 3600 } } }
    let _ ← Approval.transition idB fun h => .ok { h with decidedAt := some (now - 7200) }
    let _ ← Approval.transition idC fun h => .ok { h with expires := now - 7200 }
    Proxy.purgeApprovals retained (← Approval.listMeta) now
    check "a request decided longer ago than the retention period is deleted"
      ((← Approval.load? idB).isNone && !(← (← Approval.metaFileOf idB).pathExists))
    check "and one expired that long ago" (← Approval.load? idC).isNone
    check "a recent one is kept" (← Approval.load? id).isSome
    check "and a pending one" (← Approval.load? idS).isSome
    let log := (← Store.read? (← Dirs.auditLog)).getD ""
    check "the audit log records the deletion" ((log.splitOn "\"event\": \"purged\"").length > 1)

    -- A signature counter only moves forward, whichever tap is recorded last.
    let approver := key.approver "christian"
    Approval.updateApprover { approver with signCount := 1000 }
    Approval.updateApprover { approver with signCount := 999 }
    checkEq "a counter is never moved back"
      (((← Approval.loadApprovers).find? (·.name == "christian")).map (·.signCount.toNat)) (some 1000)
  finally
    stopOrigin port originTask

end KleisTests
