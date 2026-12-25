import Kleis.Util.Toml
import Kleis.Util.ReturnUrl
import Kleis.Dirs
import Kleis.Store
import Kleis.Policy.Grant

/-!
# Configuration

`$KLEIS_HOME/config/config.toml`, or the defaults below, which are chosen so
that a daemon started with no configuration at all does something safe and
useful: listen on the loopback, accept both interception modes, and refuse
anything it has no manifest for.
-/

namespace Kleis

/-- How the proxy expects to be reached. -/
inductive Mode where
  /-- `CONNECT` with interception: real URLs, needs the CA installed. -/
  | connect
  /-- Plain HTTP on the loopback with the origin in the path: no TLS server
  needed, and what to use before the CA is set up. -/
  | rewrite
  /-- Both, chosen per request by its shape. -/
  | both
  deriving Repr, DecidableEq, Inhabited

/-- Does this mode accept `CONNECT`? -/
def Mode.intercepts : Mode → Bool
  | .connect | .both => true
  | .rewrite => false

/-- Does this mode accept rewritten origin-form requests? -/
def Mode.rewrites : Mode → Bool
  | .rewrite | .both => true
  | .connect => false

/-- A program allowed to ask the daemon for tokens.

An issuer is how a system that hands out work — a CI runner, an agent
orchestrator — gets a token per job without holding the root key.  What it may
put in one is bounded here, by the owner, and not by the issuer: the grants it
may name, the facts it may add, and how long the result may live.

The facts are the part to be careful with.  A fact in a token's authority block
is believed by every grant, so an issuer allowed to write `repository(…)` could
satisfy any grant's repository check with it.  `facts` is therefore a list of
predicate *names* the issuer may use — `task_*` and the like — and the names the
proxy and the shipped manifests give meaning to are refused whatever it says
(`Token.reservedPredicates`). -/
structure Issuer where
  /-- The name its credential carries as `issuer(name)`. -/
  name : String
  /-- Grant names, or `prefix*` patterns, its tokens may claim. -/
  grants : List String
  /-- Predicate names, or `prefix*` patterns, its tokens may carry as facts. -/
  facts : List String
  /-- The longest a token it issues may live, in seconds.  A grant's own
  `max_lifetime` still applies. -/
  maxTtl : Nat
  /-- Where kleisd keeps this issuer's own credential, if it should: minted at
  startup when the file is missing, unreadable, revoked or within a quarter of its
  lifetime of expiring, and left alone otherwise.  For a deployment where the
  issuer runs beside kleisd and is handed the file, rather than a person running
  `kleis issuer token` and pasting the result somewhere. -/
  tokenFile : Option String := none
  /-- How long a credential written to `tokenFile` lives, in seconds. -/
  tokenTtl : Nat := 365 * 86400
  /-- Spec names, or `prefix*` patterns, it may make task tokens from by name
  (`/.kleis/v1/derive` with `spec`). A spec is the owner's statement of what a bearer
  may do; naming one here is what lets this issuer hand that out without holding a
  token for it. -/
  specs : List String := []
  deriving Repr, Inhabited

/-- Does a name match a list of names and `prefix*` patterns? -/
def namePatternsMatch (patterns : List String) (name : String) : Bool :=
  patterns.any fun p =>
    if p.endsWith "*" then name.startsWith (Str.stripSuffix p "*") else p == name

/-- May this issuer claim a grant? -/
def Issuer.mayClaim (i : Issuer) (grant : String) : Bool := namePatternsMatch i.grants grant

/-- May this issuer make task tokens from a spec by name? -/
def Issuer.maySpec (i : Issuer) (spec : String) : Bool := namePatternsMatch i.specs spec

/-- May this issuer add a fact with this predicate? -/
def Issuer.mayState (i : Issuer) (predicate : String) : Bool :=
  namePatternsMatch i.facts predicate

/-- How requests held for approval are handled (`[approvals]`; `Kleis.Approval`). -/
structure ApprovalConfig where
  /-- The origin the approval page is served from, as the approver's browser sees it —
  `https://kleis.example.org`, behind a reverse proxy that terminates TLS and forwards
  `/.kleis/approve/` and `/.kleis/enrol` to kleisd.  WebAuthn runs only on an `https` origin
  or on `http://localhost`, and an assertion names the origin it was made on, which must be
  this one.  Empty means `http://localhost:<port>`, for an approver at the daemon's host. -/
  origin : String := ""
  /-- The WebAuthn relying party id, a domain the origin is in.  Empty means the origin's
  host.  A key registered under one id does not work under another. -/
  rpId : String := ""
  /-- How long a request waits for a decision before it expires, in seconds. -/
  ttl : Nat := 86400
  /-- The largest body a held request may have.  A held request is kept whole, since the tap
  approves every byte of it. -/
  maxBody : Nat := 10 * 1024 * 1024
  /-- How much of the origin's answer to an approved request is kept for the bearer. -/
  maxResult : Nat := 1024 * 1024
  /-- The most requests that may wait for a decision at once for one token and everything
derived or attenuated from it (those sharing its authority block).  A request past it is
refused, not held: an agent cannot bury an approver, nor fill the disk, with held requests. -/
  maxPending : Nat := 32
  /-- How long a decided, withdrawn or expired request is kept, for the bearer to poll and for
  `kleis approval show`, before it is deleted, in seconds.  Counted from when it was decided,
  or from when it expired. -/
  retention : Nat := 7 * 86400
  /-- Whether a tap must also verify the approver (a PIN or a fingerprint), not only see them
  touch the key. -/
  requireUserVerification : Bool := false
  /-- Whether a key whose credential may be synced to other devices — a passkey, backup
  eligible — may be enrolled.  Off: an approval is a tap on a hardware key. -/
  allowSyncedKeys : Bool := false
  /-- A command run for every request held, with a JSON description of it on standard input —
  the link to the approval page among it — for something that tells the approver: a Zulip
  message, a push notification.  Empty for none; the daemon logs a line either way. -/
  notify : List String := []
  /-- The origins the approval page may send the approver back to after a decision, each a bare
  `https` origin (`https://inbox.example.org`): a page opened with `?return=<url>` on one of
  them links back there, and goes back on its own once the tap is decided.  Empty: the page
  never sends the approver anywhere (`Kleis.ReturnUrl`). -/
  returnOrigins : List String := []
  deriving Repr, Inhabited

/-- Everything the daemon reads at startup. -/
structure Config where
  /-- The address to listen on.  The loopback by default: a credential proxy
  reachable from the network is a credential server. -/
  listenHost : String := "127.0.0.1"
  /-- The port. -/
  listenPort : UInt16 := 8080
  /-- Which interception modes to accept. -/
  mode : Mode := .both
  /-- A trust store for verifying origins, or empty for the system one. -/
  upstreamCaFile : String := ""
  /-- The largest header block accepted from a client. -/
  maxHeadSize : Nat := 65536
  /-- The largest body prefix handed to a decoder, unless a manifest says
  otherwise. -/
  maxDecodePrefix : Nat := 65536
  /-- The largest number of body facts, unless a manifest says otherwise. -/
  maxBodyFacts : Nat := 256
  /-- How many requests one connection may carry before it is closed. -/
  maxRequestsPerConnection : Nat := 100
  /-- How long an idle connection to an origin is kept for reuse, in seconds.
  Zero turns reuse off. -/
  upstreamIdleSeconds : Nat := 30
  /-- How long a connection — a client's, or one to an origin — may go without a byte
  read or written before it is closed, in seconds.  Zero never closes one.  A peer that
  goes silent otherwise holds a thread, two descriptors and its buffers for as long as
  the daemon runs. -/
  idleTimeoutSeconds : Nat := 300
  /-- How long closing a connection waits for what was written to go out, in seconds,
  before the socket is closed anyway.  A peer that stopped reading without going away
  would otherwise keep the descriptor, and whatever was writing to it, until it read
  again.  Zero closes at once, without a graceful shutdown. -/
  closeGraceSeconds : Nat := 5
  /-- How many client connections are served at once.  One past it is answered 503 and
  closed: each holds a thread, and without a bound a burst of them would hold as many
  as it liked. -/
  maxConnections : Nat := 1024
  /-- Whether to write an audit record for every decision. -/
  audit : Bool := true
  /-- Hosts no manifest claims that a bearer may still reach through this
  proxy, as host patterns (`*`, `*.example.com`, `example.com`).

  Empty by default, which is the design's stance: a credential proxy, not an
  egress path.  It is here for the deployment where every program in a sandbox
  is pointed at the proxy with `HTTPS_PROXY` — a package manager, a toolchain
  downloader, the agent's own model API — and where listing every such host in
  `NO_PROXY` instead is a list that is always one host short.

  What passes through is a blind tunnel: no interception, no credential, no
  policy beyond "the bearer presented a valid token".  The tunnel is audited. -/
  passthrough : List String := []
  /-- The ports a passthrough host may be reached on.  443 alone by default: what a
  sandbox needs beyond the manifests is HTTPS, and a tunnel to any port of any host
  is a way to anything that listens. -/
  passthroughPorts : List Nat := [443]
  /-- Whether passthrough may reach internal addresses — loopback, private,
  link-local (`Net.Tcp.isInternal`).  Off by default: with `passthrough = ["*"]`
  a bearer could otherwise tunnel to the daemon's own host, the cloud metadata
  service, or anything on the deployment's internal network. -/
  passthroughInternal : Bool := false
  /-- The programs allowed to ask for tokens. -/
  issuers : List Issuer := []
  /-- The extensions enabled, by name (`Kleis.Service.Extension`). -/
  extensions : List String := []
  /-- Hosts an extension with dynamic hosts claims besides its accounts', by extension:
  `[extension.zulip] hosts = [...]`. A request there is refused with a reason rather than
  passing through, even before any account is bound to it. -/
  extensionHosts : List (String × List String) := []
  /-- Requests held for approval. -/
  approvals : ApprovalConfig := {}
  /-- The oldest installed credential record format the daemon uses, from
  `[credentials] require_format`; 0, the default, uses every format it can read.  Set to 3
  once `kleis credential migrate` has run, a record in an older format is refused rather
  than spent — a copy of one restored from a backup included, whose configuration its
  ciphertext does not bind and could have been changed. -/
  requireFormat : Nat := 0
  deriving Repr, Inhabited

/-- The address listened on, as it is written in a URL: an IPv6 address in brackets. -/
def Config.listenAuthority (c : Config) : String :=
  if c.listenHost.contains ':' then s!"[{c.listenHost}]:{c.listenPort}"
  else s!"{c.listenHost}:{c.listenPort}"

/-- The origin the approval page is served from. -/
def Config.approvalOrigin (c : Config) : String :=
  if c.approvals.origin.isEmpty then s!"http://localhost:{c.listenPort}"
  else if c.approvals.origin.endsWith "/" then (c.approvals.origin.dropEnd 1).toString
  else c.approvals.origin

/-- The WebAuthn relying party id. -/
def Config.approvalRpId (c : Config) : String :=
  if !c.approvals.rpId.isEmpty then c.approvals.rpId
  else
    let rest := match Str.splitOnce? c.approvalOrigin "://" with
      | some (_, r) => r
      | none => c.approvalOrigin
    let authority := (rest.splitOn "/").headD rest
    match Str.splitOnce? authority ":" with
    | some (h, _) => h
    | none => authority

/-- May a host no manifest claims be reached through the proxy? -/
def Config.passes (c : Config) (host : String) : Bool :=
  c.passthrough.any fun p => Facts.hostMatches (Str.toLowerAscii p) (Str.toLowerAscii host)

/-- May a passthrough host be reached on this port? -/
def Config.passesPort (c : Config) (port : Nat) : Bool := c.passthroughPorts.contains port

/-- An issuer by name. -/
def Config.issuer? (c : Config) (name : String) : Option Issuer :=
  c.issuers.find? (·.name == name)

/-- Read an issuer from a table. -/
private def issuerOf (j : Json) : Except String Issuer := do
  let some name := j.str? "name" | throw "an issuer needs a `name`"
  let strings (k : String) := (j.arr? k).filterMap Json.asString?
  let maxTtl ← match j.str? "max_ttl" with
    | none => pure 86400
    | some d => match Policy.parseDuration? d with
      | some n => pure n
      | none => throw s!"`{d}` is not a duration"
  let facts := strings "facts"
  for p in facts do
    if p == "*" || p.isEmpty then
      throw s!"the issuer `{name}` may not be allowed every fact; name a prefix such as `task_*`"
  let tokenTtl ← match j.str? "token_ttl" with
    | none => pure (365 * 86400)
    | some d => match Policy.parseDuration? d with
      | some n => pure n
      | none => throw s!"`{d}` is not a duration"
  pure { name, grants := strings "grants", facts, maxTtl, tokenFile := j.str? "token_file", tokenTtl
         specs := strings "specs" }

/-- Read `listen`: `host:port`, `[v6]:port`, or a bare host on port 8080.  A port that is not
a number from 0 to 65535 is an error, not a silent 8080 or a port taken modulo 65536. -/
def parseListen (listen : String) : Except String (String × Nat) := do
  let (host, port) ← if listen.startsWith "[" then
      match Str.splitOnce? (Str.stripPrefix listen "[") "]" with
      | some (h, "") => pure (h, none)
      | some (h, rest) =>
        if rest.startsWith ":" then pure (h, some (Str.stripPrefix rest ":"))
        else throw s!"`listen = \"{listen}\"`: expected `[address]:port`"
      | none => throw s!"`listen = \"{listen}\"`: an unclosed `[`"
    else match Str.splitOnce? listen ":" with
      | some (h, p) =>
        if p.contains ':' then
          throw s!"`listen = \"{listen}\"`: an IPv6 address is written `[address]:port`"
        else pure (h, some p)
      | none => pure (listen, none)
  if host.isEmpty then throw s!"`listen = \"{listen}\"`: no address"
  match port with
  | none => pure (host, 8080)
  | some p =>
    match p.toNat? with
    | some n => if n ≤ 65535 && Str.isDigits p then pure (host, n)
                else throw s!"`listen = \"{listen}\"`: `{p}` is not a port"
    | none => throw s!"`listen = \"{listen}\"`: `{p}` is not a port"

/-- Read a configuration from TOML. -/
def Config.ofToml (source : String) : Except String Config := do
  let j ← Toml.parse source
  let (host, port) ← parseListen ((j.str? "listen").getD "127.0.0.1:8080")
  let mode ← match (j.str? "mode").getD "both" with
    | "connect" => pure Mode.connect
    | "rewrite" => pure Mode.rewrite
    | "both" => pure Mode.both
    | other => throw s!"unknown mode `{other}`"
  let limits := (j.field? "limits").getD (.obj [])
  let issuers ← (j.arr? "issuer").mapM issuerOf
  let a := (j.field? "approvals").getD (.obj [])
  let duration (k : String) (default : Nat) : Except String Nat :=
    match a.str? k with
    | none => pure default
    | some d => match Policy.parseDuration? d with
      | some n => pure n
      | none => throw s!"`approvals.{k}`: `{d}` is not a duration"
  let approvals : ApprovalConfig := {
    origin := (a.str? "origin").getD ""
    rpId := (a.str? "rp_id").getD ""
    ttl := ← duration "ttl" 86400
    maxBody := ((a.int? "max_body").getD (10 * 1024 * 1024)).toNat
    maxResult := ((a.int? "max_result").getD (1024 * 1024)).toNat
    maxPending := ((a.int? "max_pending").getD 32).toNat
    retention := ← duration "retention" (7 * 86400)
    requireUserVerification := (a.bool? "require_user_verification").getD false
    allowSyncedKeys := (a.bool? "allow_synced_keys").getD false
    notify := (a.arr? "notify").filterMap Json.asString?
    returnOrigins := ← ((a.arr? "return_origins").filterMap Json.asString?).mapM fun o =>
      match ReturnUrl.origin? o with
      | some n => pure n
      | none => throw s!"`approvals.return_origins`: `{o}` is not an https origin such as \
          `https://inbox.example.org` (no path, no user, no fragment)" }
  if approvals.ttl == 0 then throw "`approvals.ttl` must be positive"
  if approvals.maxPending == 0 then throw "`approvals.max_pending` must be positive"
  let maxConnections := (limits.int? "max_connections").getD 1024
  let requireFormat := ((j.field? "credentials").getD (.obj [])).int? "require_format"
  -- 3 is the current record format (`Credential.currentFormat`).
  if let some f := requireFormat then
    if f < 1 || f > 3 then
      throw s!"`credentials.require_format` is {f}: the record formats are 1, 2 and 3"
  if maxConnections < 1 then
    throw "`limits.max_connections` must be at least 1: with none, every connection is refused"
  pure {
    approvals
    listenHost := host, listenPort := UInt16.ofNat port, mode
    upstreamCaFile := (j.str? "upstream_ca_file").getD ""
    maxHeadSize := ((limits.int? "max_head_size").getD 65536).toNat
    maxDecodePrefix := ((limits.int? "max_decode_prefix").getD 65536).toNat
    maxBodyFacts := ((limits.int? "max_body_facts").getD 256).toNat
    maxRequestsPerConnection := ((limits.int? "max_requests_per_connection").getD 100).toNat
    upstreamIdleSeconds := ((limits.int? "upstream_idle_seconds").getD 30).toNat
    idleTimeoutSeconds := ((limits.int? "idle_timeout_seconds").getD 300).toNat
    closeGraceSeconds := ((limits.int? "close_grace_seconds").getD 5).toNat
    maxConnections := maxConnections.toNat
    requireFormat := (requireFormat.getD 0).toNat
    audit := (j.bool? "audit").getD true
    passthrough := (j.arr? "passthrough").filterMap Json.asString?
    passthroughPorts := match (j.arr? "passthrough_ports").filterMap Json.asInt? with
      | [] => [443]
      | ps => ps.map Int.toNat
    passthroughInternal := (j.bool? "passthrough_internal").getD false
    issuers
    extensions := (j.arr? "extensions").filterMap Json.asString?
    extensionHosts := match j.field? "extension" with
      | some (.obj entries) => entries.map fun (name, e) =>
          (name, ((e.arr? "hosts").filterMap Json.asString?).map Str.toLowerAscii)
      | _ => [] }

/-- Load the configuration, or the defaults if there is no file. -/
def loadConfig : IO Config := do
  match ← Store.read? ((← Dirs.config) / "config.toml") with
  | none => return {}
  | some text =>
    match Config.ofToml text with
    | .ok c => return c
    | .error e => throw (IO.userError s!"the configuration is invalid: {e}")

end Kleis
