# kleis

*κλείς, the key; κλειδοῦχος, the one who holds it.*  In a Greek temple the
kleidouchos held the key and opened the door for you; you never held the key.

A credential proxy. Somebody installs an access token for an external service
once; everybody else gets a *biscuit* that says, in datalog, what they may do
with it. They keep using `git`, `gh` and `curl` with the real URLs, and the
token itself never leaves this service.

> [!WARNING]
> **Experimental, LLM-generated, and not reviewed by a human.**
>
> This code was written by an LLM (Claude). No human has read it line by line.
> It handles credentials and terminates TLS; read it before trusting it with
> anything you would mind losing.

See [DESIGN.md](DESIGN.md) for why it is built the way it is.

## What it does

```sh
# The owner installs a token once, and says what may be done with it.
printf '%s' "$GITHUB_TOKEN" | kleis credential add github/chrisflav --service github --secret -

# A bearer gets a token that names a grant.
kleis token issue --grant ci-dev --bearer ci@build-07 --ttl 8h
```

With the proxy configured, the bearer runs ordinary commands against ordinary
URLs:

```sh
git push origin dev/feature   # allowed by the grant below
git push origin main          # 403, with the failed check quoted
```

The grant that decides this is a file:

```
check if allowed_operation($x);
check if repository("chrisflav", $r), ["kleis", "lean-biscuit"].contains($r);
reject if ref_update($ref), !$ref.starts_with("refs/heads/dev/");
allow if grant("ci-dev");
```

`reject if` rather than `check all` is not a style choice; see §4.3 of the
design for the two reasons.

`examples/` has three grants to copy from: `ci-dev` pushes to one branch prefix,
`read-only` clones and reads and cannot write, and `pr-approver` may approve
pull requests on one repository and do nothing else.

## Adding a service costs a file

Nothing in the Lean source knows that GitHub exists. A service is a manifest:
the hosts it owns, how its credential is attached, and routes turning requests
into datalog facts.

```toml
[[route]]
match = "POST github.com /{owner}/{repo%.git}/git-receive-pack"
emit  = ['operation("push")', 'repository($owner, $repo)']
```

The captures are substituted as *terms* into a template parsed once at load
time, so a repository named `a") or admin("x` is data rather than syntax.

Code is needed only for a new **wire format**, a new pure **extern**, or a new
**transport** — none of which is per-service. And even a new format has an
escape hatch: an `exec` decoder is a command that reads the body on standard
input and writes JSON on standard output. The test suite includes a CSV service
whose decoder is four lines of Python.

## Building

```sh
scripts/openssl-headers.sh # once per toolchain: the OpenSSL headers the build compiles against
lake build          # the library, `kleis` and `kleisd`
lake test           # 1700 checks: crypto vectors, decoders, policy, approvals, TLS
./scripts/integration.sh   # 130 checks: real git and curl through a daemon
```

The binaries link the static OpenSSL that ships inside the Lean toolchain (4.1.1 with Lean
v4.37.1), which comes without headers. `scripts/openssl-headers.sh` downloads that same OpenSSL
release, checks its SHA-256, and installs its headers under `.lake/openssl/include`, where
`lakefile.lean` picks them up (`KLEIS_OPENSSL_INCLUDE` points elsewhere). It needs `perl`, `make`
and a C compiler, and refuses to run when the toolchain bundles a release other than the one it
pins. A distribution's `libssl-dev` is not used: the TLS shim refuses to compile against headers
older than OpenSSL 4, and to run against a library whose version differs from its headers.

The integration test needs `git`, `curl` and `python3`.

## Interception

Two modes, and the policy engine does not know which is in use.

**Rewrite** needs no certificate: git is configured to send real URLs to the
loopback with the origin in the path.

```sh
git config --global url."http://127.0.0.1:8080/https/github.com/".insteadOf "https://github.com/"
```

Pick one mode. They are mutually exclusive, and `kleis setup --mode rewrite` or
`--mode connect` unsets the other for you.

**CONNECT** is the real thing: `HTTPS_PROXY`, a certificate minted per SNI from
a local CA, TLS terminated and re-established to the origin with full
verification. `kleis setup` prints what to configure and where. The CA goes into
git's and curl's trust configuration, never into the system store.

```sh
eval "$(kleis setup --mode connect --token "$TOKEN")"
```

A client that pins certificates cannot be intercepted, and is not pretended
otherwise: it gets rewrite mode or a host-level grant.

The daemon verifies every origin, and checks at startup that its trust store
actually loaded rather than finding out on the first request. If your OpenSSL
was built somewhere other than where it runs, set `upstream_ca_file` in
`config.toml` to your system bundle.

## Commands

```
kleis setup            what to configure, and where
kleis service          list and inspect manifests
kleis grant            list and inspect grants
kleis credential       install, list, remove and migrate credentials
kleis token            issue, attenuate, inspect, list and revoke
kleis issuer           list issuers, and mint an issuer's credential
kleis audit            tail the log, or verify its hash chain
kleis check            run a request against a policy without a proxy
kleisd                 the daemon
```

`kleis check` is the one worth knowing about. A grant is datalog, datalog is
easy to get subtly wrong, and this asks "would this be allowed" from a shell:

```sh
kleis check --token "$T" --method POST \
  --url https://api.github.com/repos/chrisflav/kleis/pulls/7/reviews \
  --content-type application/json --body '{"event":"APPROVE"}' --facts
```

## Specs, and tokens that name them

A grant is datalog; a **spec** is the same thing said in a service's own words, for a bearer
with accounts on several services — an agent's identity, say:

```
spec secretary
  description "Reads and files Christian's mail and keeps his calendar."
  max_ttl 24h

  account mail/christian
    allow read, flag, move
    allow send where recipient all ends_with "@merten.dev"

  account caldav/christian@dav.example.org
    allow read
    allow write, delete where path starts_with "calendars/christian/personal/"
```

A CalDAV `MOVE` or `COPY` touches two places: `path`, its source, and `destination`. A line
bounding `path` and not `destination` admits only requests without a destination, so the bound
cannot be left through a move; to admit moves within it, bound both
(`… where path starts_with X and destination starts_with X`). The pairing runs one way: a line
bounding only `destination` admits copies and moves into it from any `path`.

Each `account` block compiles into one grant (`kleis spec compile secretary` prints it). A
token names the spec — `kleis token issue --spec secretary` — and the spec is resolved per
request, so editing it changes what every token naming it may do. Operation names, groups and
fields come from the service's **extension** (`extensions/`: GitHub, Zulip, CalDAV, Google Calendar, mail), so a
typo is a load error rather than a policy that allows nothing. An account of a service whose
servers vary (Zulip, CalDAV) names its hosts, and is never spent on another.

Every token has a **card**, plain text saying what it lets its bearer do, generated from the
spec: `kleis card --token T`, or `GET /.kleis/v1/card` with the token. `GET /.kleis/v1/setup`
returns what a sandbox needs to use the token with ordinary clients — a placeholder
`GH_TOKEN`, a `~/.zuliprc`, the `kleis-mail` client — and nothing secret.

An issuer allowed a spec (`specs = ["secretary"]`) makes a token per task with
`POST /.kleis/v1/derive`: from the spec, with the task's facts and a narrowing
(`"mail: only read"`), or from a token handed in, narrowed further. Each has one revocation id
of its own. A narrowing line is one of

- `mail: only read, flag` — the service's requests are confined to those operations or groups;
- `services: mail, github` — the token reaches no other service (passthrough is not a service);
- `github: repositories leanprover/lean4, leanprover-community/batteries` — the service's
  requests are confined to those repositories, named without regard to case, and a request
  about no repository at all (`GET /user`, a search, GraphQL) is refused.

Lines accumulate: each takes something away, and none gives anything back. A repository
narrowing confines what kleis forwards to the service; a host the configuration lets through
as passthrough — `raw.githubusercontent.com` under `passthrough = ["*"]` — is a blind tunnel
it does not reach. And since GitHub serves objects and archives across a whole fork network
(`archive/<sha>`, a fetch's `want <oid>`), never list a fork of a repository the token must not
reach, nor the repository it was forked from. [docs/design/specs.md](docs/design/specs.md) is the
design.

## Requests that wait for a yes

Some requests are fine in principle and should still go out only after the owner has said yes
to *this one* — mail to a third party, a payment, a calendar change. A grant says so with
`approve` where it would say `allow`:

```
approve if operation("send");
allow if operation("read");
```

and a spec with an `approve` line (`approve send`, beside `allow send where recipient all
ends_with "@merten.dev"`). A request it matches is **held**: not sent, kept whole, and answered
`403` with an approval id. The owner opens the approval page kleisd serves, reads what the
request is — for mail its recipients, subject, text and attachments — and taps a hardware
security key. The WebAuthn challenge is the hash of the exact stored request, so the tap
approves those bytes and nothing else; kleisd verifies it against the enrolled keys, decides the
request again as the token stands now, sends it once, and keeps the answer for the bearer to
poll at `GET /.kleis/v1/approvals/<id>`. A page opened with `?return=<url>` on an origin listed in
`approvals.return_origins` goes back there once the tap is decided.

```sh
kleis approver enrol --name christian-yubikey   # prints a one-time enrolment link
kleis approval list                             # what is waiting
```

A held request is bound to the asking token's identity and the grant, not to the token: while
any token of that identity is valid, it waits until its own expiry (`approvals.ttl`, 24 h), so a
token rotated every few hours does not take its pending requests with it. When it is approved, it
is decided again as the identity's current token would decide it, under the grant as it is then;
if the grant no longer admits it, or no token of the identity is valid any more, it is not sent
and is marked `failed` (or `withdrawn`) with the reason. A request of a token without an identity
— attenuated, or with an unnamed bearer — is withdrawn once its token is revoked or expired, and
the page offers no tap for it. A bearer's new token, issued alike to the same named bearer, sees
and may withdraw what its earlier tokens asked for (and where each stands, not the origin's
answer); no other token does. A token whose
bearer was left out (`unnamed`, `<issuer>:unnamed`) is matched to nobody else's, so an issuer
must give each principal a distinct `bearer` for its rotated tokens to find their requests — and
must never give two principals the same one.

Revoke a token for rotation with `kleis token revoke <id>`: what it held waits on for the
identity's next token. Revoke a token that was stolen, leaked or otherwise compromised with
`kleis token revoke <id> --compromised --reason "laptop stolen"` (or `"compromised": true` and a
`"reason"` on `POST /.kleis/v1/revoke`): every request it — or an attenuation of it — held is
withdrawn with the reason, whichever other token of its identity is valid, because whoever holds
the token may have asked for them. Denials, withdrawals, expiry and every tap are in the audit log.
[docs/design/approvals.md](docs/design/approvals.md) is the design.

## Tokens for jobs

A grant may spend several credentials and chooses one per request: by resource
(`[[credential_route]] resources = ["acme/*"]`), by its own rules
(`use_credential("…") <- repository($o, $r), task_upstream($o, $r)`), and
otherwise its fallback — a `credential`, or none for `anonymous = true`.  A
route can remember what a successful request made (`on_success`), so a token
that created a repository may then push to it.  A token may also name several
grants, for a bearer working across services.

A program that hands out work — an orchestrator, a CI runner — is configured as
an *issuer* and mints a token per job over HTTP, without the root key:

```sh
curl -H "Authorization: Bearer $ISSUER" -d '{"grants": ["orchestra-fork"], "ttl": "8h",
  "facts": [{"name": "task_fork", "terms": ["bot", "proj"]}]}' \
  http://127.0.0.1:8080/.kleis/v1/tokens
```

It may name only the grants and state only the facts its configuration allows,
and revoke only what it issued; a revocation takes effect at once.
`examples/orchestra/` is a complete setup for an agent orchestrator.

## What is guaranteed, and how

Two things are enforced by the type checker rather than by review:

- **Nothing is forwarded without a decision.** The function that attaches a
  credential takes an `AuthorizedRequest`, and the only thing that constructs
  one is the authorizer.
- **A credential goes only where the manifest bound it.** `Secret` has a
  private field and one elimination, which checks the host — and is checked
  again after every redirect.

Attenuation is monotone by construction: a bearer can narrow a token offline,
and a block can only ever add checks. Revoking a token revokes every
attenuation derived from it.

The audit log is hash-chained and replayable: authorization is a pure function
of the facts, and the facts are in the record.

## Running it as a service

`docker/Dockerfile` builds an image with `kleisd` and `kleis` in it, published as
`ghcr.io/chrisflav/kleis:<commit>` from master.  Configuration is read from
`/kleis/config` and state kept in `/kleis/data`.  For a deployment whose secrets
already live somewhere — sops, a Kubernetes secret — nothing needs to be
installed into kleis's own encrypted store:

- a credential declared in `config/credentials/*.toml` names a `secret_file`, read
  when the credential is spent, so a rotation needs no restart;
- `KLEIS_ROOT_KEY_FILE` names the root key, so tokens survive the data directory;
- an `[[issuer]]` with a `token_file` has kleisd keep that issuer's credential
  there, renewed at startup before it expires, for an issuer running beside it.

Passthrough reaches public addresses on port 443 only, unless `passthrough_ports`
and `passthrough_internal` say otherwise; a credential goes out over https only,
unless its manifest sets `allow_plaintext` (for a local test origin).  kleisd's own
calls — an OAuth token endpoint, a GitHub App's `api` — are https only (plain http
to a loopback host only with `KLEIS_FETCH_PLAIN_LOOPBACK=1`, for tests).

An installed credential's record binds its whole configuration — token endpoint,
`api`, `command`, hosts — to its encrypted material, so a record edited on disk
no longer decrypts.  Records installed by versions before this (formats 1 and 2)
bound only the name, service, provider and hosts; they still work, kleisd names
them at startup, and `kleis credential migrate` rewrites them in the current
format (as does installing the credential again).  Check what `kleis credential
list` shows for them before migrating: the configuration a record has then is
the one that gets bound.

Migrating does not stop an old record coming back.  The master key is unchanged, so
a format 1 or 2 copy of a record restored from a backup or a snapshot of the store
decrypts again, and since those formats never bound the configuration it can be
restored with any token endpoint, `api` or `command`.  Once every record is
migrated, set

```toml
[credentials]
require_format = 3
```

and kleisd refuses to spend a record in an older format, naming it at startup and
answering a request that needs it with an error.  Without the setting, such a
record is used as before.  Declared credentials (`secret_file`) are not affected.

kleisd serves at most `[limits] max_connections` client connections at once
(1024 by default, at least 1) and answers 503 to one more.  A value below 1 is a
configuration error.

Each connection being served holds at least two open files, the client's socket and
the origin's, so the limit on open files has to be well above twice
`max_connections`.  At startup kleisd raises its soft limit to the hard one and warns
if that is still less than `2 × max_connections + 64`.  It also checks every 10 s
and warns once the open files pass 80 % of the limit
(`kleis: warning: <n> of <limit> open files in use`).  A process that runs out
cannot accept connections, and clients then see resets, empty replies and aborted
`CONNECT`s.  Under systemd the hard limit is the unit's `LimitNOFILE` (on NixOS,
`systemd.services.kleisd.serviceConfig.LimitNOFILE`):

```ini
[Service]
LimitNOFILE=65536
```

With Docker, use `--ulimit nofile=65536:65536`.

### Upgrading

- `[limits] max_connections` below 1, which used to refuse every connection, is now
  a configuration error and kleisd does not start.
- A TOML file (configuration, manifest, grant, spec, declared credential) that has
  the same `[table]` header twice is now an error, as a key set twice already was.
  Before, the two tables were silently merged.  Merge them into one.
- `[credentials] require_format` is new and off by default (see above).

A connection, the client's or the one to an origin, on which no byte has been read
or written for `[limits] idle_timeout_seconds` (300 by default) is closed.  Without
this limit, a peer that has gone silent would keep a thread and two descriptors for
as long as kleisd runs.  The timeout counts silence, not total time, so a long
download or a steady stream is never cut off.  What it does close is any proxied
response or tunnel that sends nothing for that long: a server-sent-event stream
quieter than the timeout, or an API call whose origin takes longer than that before
its first byte.  Raise the value for such a service, or set it to 0 to turn the
timeout off.  Each idle close is logged as
`kleis: <peer>: closed after <n> s without a byte read or written`, and a request it
cuts short is audited as an upstream failure with that reason.

```toml
[limits]
idle_timeout_seconds = 900
```

Closing a connection waits at most `[limits] close_grace_seconds` (5 by default) for
what was written to it to go out.  A peer that stops reading without going away used
to keep the connection's descriptor, and the task writing to it, until it read again
or the kernel gave up: the graceful shutdown waited behind the stalled write.  Now the
socket is closed once the grace period is over, and the stalled write fails.  The idle
timeout closes a connection at once, without waiting for a shutdown, and a write it
cuts off fails with the idle reason.  Setting `close_grace_seconds = 0` closes every
connection at once.

## Licence

Apache 2.0. See [LICENSE](LICENSE).

## Dependencies

One: [lean-biscuit](https://github.com/chrisflav/lean-biscuit), which brings
the token format, the datalog engine, and the curve arithmetic the local CA
signs with and approvals are verified with.  The WebAuthn relying-party checks
(`Kleis/WebAuthn`) are adapted from [pyle](https://github.com/chrisflav/pyle). The credential encryption (ChaCha20-Poly1305, PBKDF2), the JSON and
TOML readers, the HTTP stack and the X.509 encoder are written here, and
checked against published test vectors.
