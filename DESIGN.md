# kleis

*κλείς, the key; κλειδοῦχος, the one who holds it.*  In a Greek temple the
kleidouchos held the key and opened the door for you; you never held the key.

A credential proxy. Somebody installs an access token for an external service
once; everybody else gets a *biscuit* that says, in datalog, what they may do
with it. They keep using `git`, `gh`, `curl` and the real URLs — the token
itself never leaves this service.

The design goal that shapes everything below: **adding a new upstream service
must not require writing Lean.** A service is a file. What follows is mostly an
argument about where to draw that line so it is actually true, and what the
handful of things on the code side of it are.

## The three parties

- The **owner** holds an upstream credential and installs it here, together with
  *grants*: named datalog rules saying under what conditions the credential may
  be spent.
- The **bearer** holds a biscuit naming a grant. They can attenuate it offline —
  narrow it to one repository before handing it to a CI job — without asking
  anybody.
- The **upstream** sees an ordinary authenticated request and knows nothing
  about any of this.

```
 bearer                    kleisd                        upstream
   │                         │                             │
   │ git push (real URL,     │                             │
   │ proxy + biscuit)        │                             │
   ├────────────────────────▶│  extract facts              │
   │                         │  authorize (biscuit+grant)  │
   │                         │  bind credential            │
   │                         ├────────────────────────────▶│
   │                         │◀────────────────────────────┤
   │◀────────────────────────┤  audit                      │
```

## Non-goals

- Not a general egress firewall. It gates requests that spend *a credential it
  holds*; a host no manifest claims is refused, unless the configuration names
  it for `passthrough`, in which case it is a blind tunnel and nothing more.
  An anonymous grant (§4.6) is the one way a claimed host is reached without a
  credential, and it is still a grant: something somebody wrote down.
- Not a secret manager for humans. Secrets go in, they do not come out.
- No attempt to defeat certificate pinning. A client that pins cannot be
  intercepted, and the answer is to use the non-intercepting mode for it.
- v1 is HTTP(S) only. `git+ssh` is left a seam, not a feature.

## What is data and what is code

This is the load-bearing table of the whole design.

| Concern | Where it lives | Adding one costs |
| --- | --- | --- |
| A service (github, gitlab, npm, AWS, an internal API) | a manifest file | a file |
| What a request *means* (push, approve-PR, publish) | manifest routes + datalog rules | a file |
| Who may do it | grant datalog + the bearer's biscuit | a file, or an offline attenuation |
| How the credential is attached | manifest injection template | a file |
| Where the credential comes from | credential provider | a file, if `exec` will do |
| A **wire format** (JSON, form, git pkt-line, protobuf) | a decoder | Lean |
| A **pure helper** datalog lacks (glob, CIDR, semver) | an extern | Lean |
| An **interception mode**, a transport | Lean | Lean |

So: any service that speaks HTTP with a body format we already decode needs no
code at all. A service speaking a format we have never seen needs one decoder —
once, for the *format*, not for the service. That is the honest boundary, and
`exec`-shaped escape hatches exist on both sides of it (§7, §5.4).

## 1. Request lifecycle

One pass, one seam per stage. Every stage is a pure function except the two ends.

```
  Listener ─▶ Identity ─▶ Interceptor ─▶ Decoder ─▶ Facts ─▶ Authorizer
                                                                │
                                            Audit ◀─────────── allow(i)/deny
                                                                │
                                       Upstream ◀── Credential binding
                                                                │
                                       Response ─▶ Facts ─▶ Transform ─▶ client
```

1. **Listener** accepts a connection (`Std.Internal.UV.TCP`, or a unix socket).
2. **Identity** resolves the bearer's biscuit from the connection (§4.1) and
   verifies its signature chain against our root key. No biscuit, no service.
3. **Interceptor** obtains a plaintext HTTP request (§6).
4. **Decoder** turns the body's leading bytes into a datalog value (§3.3).
5. **Facts** normalises request and body into a fact set (§3).
6. **Authorizer** assembles manifest ∪ grant ∪ token ∪ ambient facts and runs
   biscuit authorization (§4).  An `approve` decision stops here: the request is
   held until a person approves it, and resumes at step 7 then (§4.9).
7. **Credential binding** is the *only* place a secret is read, and it consumes
   a value that only step 6 can produce (§5.3).
8. **Upstream** re-establishes real, fully verified TLS to the origin.
9. **Response** may itself be turned into facts and checked or transformed (§8).
10. **Audit** records the decision, the facts and the token's revocation ids so
    it can be replayed offline (§9.3).

## 2. The request model

Everything downstream of the interceptor sees one type, and it is deliberately
close to `LeanBiscuit.Datalog.Value` so that it needs no translation:

```lean
structure Request where
  method  : String
  scheme  : String
  host    : String
  port    : Nat
  path    : String
  segments: Array String
  query   : Array (String × String)
  headers : Array (String × String)   -- names lowercased
  body    : BodyRef                   -- streamed; see §8
```

`Value` already has integers, strings, dates, bytes, booleans, null, sets,
arrays and maps. A decoded JSON body *is* a `Value` with no lossy step, and
biscuit datalog can look inside it with `.get()`, `.contains()`, `.all()` and
`.any()`.

## 3. From bytes to facts

Three layers, in increasing order of how much the manifest gets to say.

### 3.1 Primitive facts — mechanical, always present

Emitted by the proxy for every request, with no manifest involvement:

```
request_method("POST");
request_host("github.com");
request_path("/chrisflav/kleis.git/git-receive-pack");
request_segment(0, "chrisflav");
request_segment(1, "kleis.git");
request_segment(2, "git-receive-pack");
request_header("content-type", "application/x-git-receive-pack-request");
request_query("per_page", "10");
request_size(4823117);
time(2026-08-28T21:00:00Z);
```

### 3.2 Body facts — the decoded body, flattened

The decoded body is emitted **twice**: once whole, as a single map/array term,
and once flattened to one fact per node, keyed by its path.

```
request_body({"title": "…", "base": "main"});
body(["title"], "Fix the thing");
body(["base"], "main");
body(["updates", 0, "ref"], "refs/heads/main");
body(["updates", 1, "ref"], "refs/heads/wip");
```

The flattening is what makes this work at all. Datalog cannot unnest an array
into facts, so `$body.get("updates")` gives you a value you can only test with a
closure — fine for "all of them satisfy a constant predicate", useless for "join
each of them against a rule". One fact per node fixes that: an array index
becomes an ordinary variable, and a rule can quantify over the elements.

```
ref_update($ref) <-
  body($p, $ref),
  $p.length() == 3, $p.get(0) == "updates", $p.get(2) == "ref";
```

Flattening is bounded by `maxBodyFacts` (default a few hundred), which counts
every fact it would emit — one per scalar, two per array or object, so empty
containers are not free — and by a nesting depth of 64. Exceeding either emits
`body_truncated(true)` and *nothing else from the body*, not even the whole-body
term, and the authorizer refuses on that fact (§4.2): a body too big to reason
about is a refusal rather than a blind spot. The authorizer's `maxFacts` is
sized from the manifest's `maxBodyFacts`, so a body within it always fits.

Every step before that is linear in the bytes, because a bearer chooses them.
The body is read as it arrives, once: chunked framing by a reader that carries
its place from one read to the next and holds no more than a line of it, and the
decoder asked again only when at least what it wanted has arrived and at least
twice what it last saw, so a client sending a byte at a time, or a decoder
asking for a little more each time, costs a bounded number of passes over the
prefix. A client out of `maxPrefixReads` (16384) reads — one writing a large
body in pieces of under about 128 bytes — is relayed undecoded, and so refused
by any grant reading the body. A request or response head is searched once as
it arrives, from where the last search stopped, and parsed once it has ended.

The framing is read strictly, so that where a message ends never depends on how
its bytes arrived or on which reading a downstream server prefers. A head's lines
end in CRLF and nothing else: a bare LF or a bare CR is refused, and only
`CRLF CRLF` ends it. A chunk size is one to sixteen hexadecimal digits, with no
space around it, optionally followed by `;` and an extension of no control
characters; CRLF ends every size and trailer line and follows every chunk's data;
a trailer is a `name:value` field, and the section ends at an exactly empty line
— a line of spaces is neither. And a chunked request body is not forwarded as it
arrived: kleis writes it again (`Chunked.Reader.emitted`), one chunk per run of
data in its own size lines, no extension, and a bare terminator. Trailers are
read, checked and dropped: no policy decides on them, so sending them on would
put fields past the grant that it never saw, and a server that read them
differently from kleis would be reading a request kleis did not decide on.

Nor does the head kleis sends upstream take its framing from the client. A
`Connection` field names fields private to one hop, and honouring that by
stripping them at forwarding time once let a client name `Content-Length` away:
the head reached the origin with no length while kleis still relayed the body,
which the origin then read as the next request — on a connection pooled for the
next bearer. So a request or response whose `Connection` names `Content-Length`,
`Transfer-Encoding` or `Host` is refused (400 to a client, 502 for an origin's);
what `Connection` names is stripped when the request is read, before a credential
or anything else kleis adds, so nothing added can be named away; and the forwarded
head always carries the framing kleis relays by — `Content-Length: n` for `n`
bytes, `Transfer-Encoding: chunked` for a body kleis frames again, nothing for no
body (`Content-Length: 0` where the client sent one) — and a relayed response the
length kleis keeps to. `Upgrade` may still be named, as `Connection: Upgrade` is
how an `h2c` or WebSocket upgrade is asked for: kleis strips `Upgrade` whatever
`Connection` says and forwards no upgrade, so naming it changes nothing.
`X-HTTP-Method-Override`, `X-HTTP-Method` and `X-Method-Override` are removed from
every request as it is read (`Model.Request.ofWire`), passthrough hosts included: a
server honouring one would run another method than the one decided on, and kleis does
not know which servers do. JSON nests at most 128 deep in the reader and long numbers
stay text; a form stops at 4096 pairs; GraphQL and multipart are read without
rescanning. What is left superlinear is the datalog engine itself, in the number
of facts — which `maxBodyFacts` bounds: a body near that limit takes up to about
0.18 s to decide, against under 15 ms at 64 KiB and about 0.5 s at 2 MiB for
anything else measured.

A body has three states, not two, and the third was learned the hard way:

| Facts | Meaning |
| --- | --- |
| `body_opaque(false)` | a decoder read it, and the `body` facts are there |
| `body_opaque(true)`, `body_undecodable(false)` | no decoder was configured for its media type — nobody was asked to look |
| `body_opaque(true)`, `body_undecodable(true)` | a decoder *was* configured and could not read it |

The last is far more suspicious than the middle one: the manifest claimed to
know what those bytes are and they are not. The authorizer refuses on it
directly, because otherwise every `reject if` over body facts is vacuously
satisfied by a body nobody could parse — and `reject if` is exactly what a
grant should be using (§4.3).

### 3.3 Decoders — the first code-side seam

```lean
inductive Decoded where
  | need (atLeast : Nat)            -- undecided, feed me more bytes
  | done (value : Value) (consumed : Nat)
  | opaque                          -- structurally undecodable; body is bytes

structure Decoder where
  name    : String
  media   : Array String            -- content types it claims
  step    : Bytes → Bool → Decoded  -- bytes so far, is-eof
```

Decoders are **prefix** decoders, and that is a requirement, not an
optimisation. A `git push` is a 4 MB packfile whose ref updates sit in the first
few hundred bytes; a decoder that had to see the whole body would make the
proxy buffer every push. `step` gets a growing prefix and either decides or asks
for more, up to `maxDecodePrefix`; the remainder streams through untouched.

Shipped: `json`, `form`, `multipart` (headers only), `git-receive-pack`,
`git-upload-pack`, `none`. Two escape hatches so an unknown format need not
block anyone: `exec` (a subprocess reading a prefix on stdin and writing JSON on
stdout — pays a process per request, so it is for the long tail) and `opaque`,
which yields no body facts and therefore, given the `deny` preamble, no
authority to do anything body-dependent.

The git decoders describe a request by its `kind`: `git-receive-pack` reports
`receive-pack` with `updates`, `update_count`, `capabilities` and `signed`;
`git-upload-pack` reports `upload-pack` (protocol v0) with `wants`, `want_count`,
`haves`, `capabilities` and `done`, or `v2` with `command`, `args`, `wants` and
`ref_prefixes`. Both report `probe`: `true` only for the body git sends alone,
a single flush packet, before a request larger than `http.postBuffer`, which
keeps the `kind` of the request it announces and carries no updates or wants,
so a grant keyed on the kind passes the probe of a large push or fetch as it
would the request itself.

### 3.4 Routes — where new terms are minted

Datalog can filter but it cannot *compute a new term in a rule head*: externs
evaluate inside expressions, and expressions only decide whether a rule fires.
So `kleis.git ↦ kleis` cannot be a rule. Routes cover exactly that gap, and are
the only bespoke syntax in the system:

```toml
[[route]]
match = "POST github.com /{owner}/{repo}.git/git-receive-pack"
emit  = ['operation("push")', 'repository($owner, $repo)']

[[route]]
match = "PUT api.github.com /repos/{owner}/{repo}/pulls/{number:int}/merge"
emit  = ['operation("merge_pr")', 'repository($owner, $repo)', 'pull_request($number)']
```

Segment captures are `{name}`, typed with `:int`, `:date` or `:hex` (one to 64
lowercase hexadecimal digits, a service's generated id), suffix-trimmed with
`{repo%.git}`, and `{rest*}` swallows the tail. Captures may also come from
headers, query parameters and body paths (`{ref<-body:["updates",0,"ref"]}`).
A route that matches emits its facts with the captures substituted. No route
matching a request is not an error — it simply means the semantic facts are
absent, and the grant's checks fail closed.

### 3.5 Manifest rules — plain biscuit datalog

Everything else the manifest wants to say is ordinary datalog over §3.1–3.4,
parsed by `LeanBiscuit.Parser`, and therefore already tested, printable and
diffable:

```
protected_ref($r) <- ref_update($r), $r.starts_with("refs/heads/release/");
deletes_ref($r)   <- body($p, $new), $p.get(2) == "new", $new == "0000000000000000000000000000000000000000";
```

## 4. Authorization

### 4.1 Identifying the bearer

The biscuit rides on the *hop*, never on the request that goes upstream:

- `Proxy-Authorization: Bearer <biscuit>` — works for `git` (`http.proxy` with
  credentials, `http.extraHeader`), `curl`, and anything honouring `HTTPS_PROXY`.
- a per-session unix socket, bearer identified by peer uid — for a sandbox that
  should not be able to read its own token at all.
- a per-bearer ephemeral listener port, for tools that cannot set proxy kleis.

Whichever it is, `Proxy-Authorization` and any client-supplied `Authorization`
are stripped before the request is forwarded.

### 4.2 What each party contributes

| Contributor | Kind | Meaning |
| --- | --- | --- |
| service manifest | facts, rules | what the request *is* |
| grant (owner) | facts, checks, policies | what may be done with the credential |
| biscuit authority (issued by us) | facts, checks | which grant, which bearer, expiry |
| biscuit blocks (bearer, offline) | checks | self-imposed narrowing |
| ambient | facts | time, client identity, request id |

Biscuit's evaluation order gives us the property we want for free: every check
from every block must pass, and blocks can only ever *add* checks. Attenuation
is therefore monotone by construction — a derived token can never authorize
something its parent would not (§10.3).

### The guards the authorizer adds

Four **checks**, not policies. A check is order-independent — it must pass
whichever `allow` matched — whereas a policy appended after the grant's would
never be reached once an earlier `allow` had matched:

```
check if body_truncated(false);     // a body too large to flatten
check if body_undecodable(false);   // a body a configured decoder could not read
reject if operation("unrouted");    // a request no route of the manifest matches
reject if request_unreadable($s);   // a capture a matching route could read two ways
```

`request_unreadable(source)` is asserted when a route matching the request captures
a header or query parameter the request gives more than once, or a `header_path`
whose URL is not one on the request's host without dot segments: the origin may read
it otherwise than the grant's conditions did, so it is refused rather than decided on
one reading.

`operation("unrouted")` is what a request to a managed service gets when no route
of its manifest matches; no manifest may emit it. It is there so that a request is
never without an operation: a narrowing (`reject if request_service("github"),
operation($op), !["fetch"].contains($op)`) has something to reject, where a
request with no `operation` fact at all would have passed it. And it is refused
outright, so a grant that tests only facts every request has cannot allow, by
not mentioning it, a request nobody has said the meaning of.

`request_lacks(p)` is the other fact kleis asserts so that a narrowing has something
to reject: one for each of the manifest's `resources` predicates the request has no
fact under (`Service.Manifest.lacking`). Datalog cannot ask whether a fact is absent,
so `GET /user` on GitHub carries `request_lacks("repository")`, and a narrowing to
some repositories refuses it with `reject if request_service("github"),
request_lacks("repository")` where a reject over `repository($o, $r)` would never
fire. Being a fact kleis adds, nothing a token or a grant adds can take it away. It is
asserted for `operation` too — a narrowing with `only` refuses a request a route
matched without naming an operation — and for each predicate in a manifest's `lacks`
(CalDAV's `destination`, which a spec bounding `path` alone does not admit). The pairing
runs one way: a line bounding `destination` alone leaves `path`, the source of a copy or a
move, unbounded.

And one policy, appended last, so that a grant whose policies all fail to match
denies rather than falling through:

```
deny if true;
```

### 4.3 Writing a grant: four things that will bite

All four were found by running the worked example against real `git`, and all
four are in the files under `examples/` for that reason.

**A push is two requests.** `git push` first asks for the ref advertisement
(`GET /info/refs?service=git-receive-pack`) and only then sends the pack. A
grant allowing just `operation("push")` refuses the first one, and the push
fails before it starts. Datalog has no `or`, so the disjunction is a pair of
rules:

```
allowed_operation("push") <- operation("push");
allowed_operation("discover") <-
  operation("discover"), discover_service("git-receive-pack");
check if allowed_operation($x);
```

**`check all` requires at least one match.** It is the obvious way to write
"every ref update is under `dev/`", and it is wrong here: the ref advertisement
carries no ref updates at all, so `check all` refuses it. `reject if` is the
right tool — vacuously satisfied when there is nothing to reject, and it still
catches the mixed push, which is the hole `check all` was reached for in the
first place:

```
reject if ref_update($ref), !$ref.starts_with("refs/heads/dev/");
```

**`reject if` is vacuous on a body nobody could read.** That is exactly what
`body_undecodable` and its guard (§4.2) exist for. Without it, sending garbage
under a `git-receive-pack` content type would produce no `ref_update` facts,
and the rejection above would pass.

**Comments in datalog are `//`, not `#`.** The datalog lives inside a TOML
multi-line string, so TOML never sees it; `#` reaches the datalog parser and is
a syntax error rather than a comment. Relatedly, a TOML key written after a
`[[route]]` header belongs to *that table* — document-level settings such as
`max_body_facts` go at the top of the file, above every header.

### 4.4 Externs — the second code-side seam

`ExternFunc := Value → Option Value → Except String Value`, registered by the
host, callable as `$x.extern::name($y)`. They are pure filters, they never bind
variables, and the set is fixed at build time — which is precisely why the
standard set must be *service-independent*: `glob`, `cidr_contains`,
`semver_satisfies`, `path_normalize`, `json_pointer`, `hmac_verify`. A service
manifest that wants a service-specific extern is a smell and a review comment;
it should be a route or a rule.

Externs are also the natural place to say "no" to expensive things: they are
called once per candidate binding, so anything unbounded belongs in a decoder.

### 4.5 Revocation and freshness

`Biscuit.revocationIdentifiers` gives one id per block. Every id is checked
against a revocation set before authorization — revoking a parent kills every
attenuation of it, which is the behaviour you want when a laptop is lost.
Grants carry a maximum token lifetime, enforced as an authority-block check
(`check if time($t), $t < <expiry>`) rather than trusted to the server clock
alone.

A revocation reaches the running daemon without a restart: it watches the
revocation list, and the manifests, grants and credentials, and reloads when one
changes — keeping the configuration it has if the new one does not load.  A
revocation made through an issuer (§4.7) is applied in memory at once.

### 4.6 Which credential a request is spent on

Whether a request is allowed and which credential it goes out on are two
questions, answered in that order and by the same grant.  The grant decides the
first.  For the second it may name several credentials, and choose among them
per request:

1. **Routes by resource.**  A manifest says what a request is *about* —
   `resources = ["repository", "organization"]` on GitHub, read as `owner/repo`
   or `owner`.  A grant's `[[credential_route]]` maps resource patterns
   (`owner/repo`, `owner/*`, `*`) to a credential, and the most specific match
   wins.  This is the operator's word on a resource — "the `acme` repositories
   are reached with acme's token" — so it comes first.
2. **A credential the grant derives.**  `use_credential("name") <- …` in the
   grant's datalog, for what a pattern cannot say: "whatever this bearer's
   upstream is", or "GraphQL, which is about no repository".  Only a name the
   grant lists as spendable counts, and only a fact derived from the authorizer
   and the token's authority block: a bearer can append a block holding
   `use_credential(…)`, and while biscuit keeps it from satisfying the grant's
   checks it would otherwise reach the evaluated world.  A manifest may not
   derive it either.
3. **The fallback**: the grant's `credential`, or none for `anonymous = true` —
   what the grant allows and nothing routes, such as a public clone, read
   without spending anybody's token.

The choice is made once, after a single evaluation, and recorded in the audit
log.

A token may still name several grants, for a bearer that works across services
— a git host and an issue tracker on one token.  They are tried one at a time,
in the token's order, and the first that allows decides (`Kleis.Policy.Select`);
they are never merged, since a check in one would then constrain requests the
other was written for.  For one service, one grant with routes is the better
shape: one decision, and a credential chosen rather than found by trying.

### 4.6a What a bearer made

Some permissions only make sense after the fact: a bearer allowed to create a
repository should then be allowed to push to *that* repository, whose name
nobody knew when the token was issued.  A route may say what to remember when
its request succeeds — `on_success = ['created_repository($org, $name)']` — and
after a 2xx the proxy keeps those facts for the token, filed under its authority
block's revocation id (shared by every attenuation of it), and asserts them on
its later requests.  A grant then allows pushing where `created_repository`
holds.  The facts come from the manifest's templates and the request's captures,
never from the bearer, and no issuer may state them.

### 4.7 Issuers

A system that hands out work — an agent orchestrator, a CI runner — needs a
token per job, and should not hold the root key to make one.  An **issuer** is
configured in `config.toml` with the grants it may name, the fact predicates it
may state, and the longest a token may live.  Its credential is a biscuit with
`issuer(name)` and no grant; it presents that to `POST /.kleis/v1/tokens` and
gets back a token carrying `issued_by(name)` and the facts it asked for, and it
may revoke what it issued through `POST /.kleis/v1/revoke`.

The facts are the dangerous part.  A fact in the authority block is believed by
every grant, so a token stating `repository("o", "r")` would satisfy every
repository check.  An issuer may therefore only use the predicate names its
configuration lists — `task_*`, say — and the names the proxy and the shipped
manifests give meaning to are refused whatever it lists
(`Token.reservedPredicates`).  The grants are then written over those facts:
`check if repository($o, $r), task_fork($o, $r)` means "the job's own fork" for
every job, and a job's token says only which job it is.

### 4.8 Specs, task tokens and cards

A **spec** (`config/specs/*.kleis`, `Kleis.Spec`) says what a bearer with accounts on several
services may do, in each service's own vocabulary, and compiles into one ordinary grant per
account — so everything above holds of it. A token names it with `spec(name)` in its authority
block, read there and nowhere else, and resolved per request (`Policy.candidates`): the spec
file says what its tokens may do now. A compiled grant begins `check if spec(name)`, so it
cannot be reached by naming it as a grant.

An issuer allowed a spec makes a token per task with `POST /.kleis/v1/derive`, with the task's
facts in an authority block kleis writes, exactly as `/tokens` does; or narrows a token it was
handed, with a block of checks and no facts. A narrowing is `reject if request_service(…)`
rather than `check if`, because a token's checks are also evaluated with no request at all
(`Proxy.tokenHolds`). It confines a service to some operations (`mail: only read`), a token
to some services (`services: mail, github`), or a service to some repositories (`github:
repositories leanprover/lean4, leanprover-community/batteries`, matched without regard to case,
and refusing every request about no repository); several lines accumulate as an intersection.
Every token has a **card**, prose generated from the spec, and a
**setup**, what a sandbox needs to use it with ordinary clients, both served to its bearer.

An account of a service whose servers vary (Zulip, CalDAV) names its hosts
(`Credential.Record.hosts`); the secret carries them to `bind`, which refuses any other host,
after a redirect as before it. [docs/design/specs.md](docs/design/specs.md) is the whole design,
and what a review of it changed.

### 4.9 Approvals: `approve if`

A third policy effect beside `allow` and `deny`.  `approve if …` that matches, with every check
passing, neither forwards nor refuses: the request is **held** — kept whole, with the token that
made it — and the bearer is answered `403` with an approval id.  It is sent, once and exactly as
held, when a person taps an enrolled hardware security key on the approval page kleisd serves;
the WebAuthn challenge is the hash of the stored request, so the tap approves those bytes and no
others.  A spec says it with an `approve` line.

To biscuit an approval is an `allow` (`Policy.markApprovals` rewrites `approve if`, and records
which policy indices it rewrote), so the decision stays pure and replayable; `Policy.run` turns
an `allow` at such an index into `Decision.approve`, which carries a `PendingRequest` instead of
an `AuthorizedRequest`.  The one way from the first to the second is `PendingRequest.release`,
which wants an `Approval.Confirmed` — made only by `Approval.confirm`, from an assertion that
verified, over this request's digest.  So §10.1 extends to held requests: sending one without a
verified tap over its bytes does not compile.

On approval the request is decided again from scratch, as the token and the grant stand then,
and sent only if that decision is still `approve` (or `allow`).  A record moves out of `pending`
once, under a lock, and is marked `approved` before anything is sent, so a request is sent at
most once; one interrupted mid-send is marked `failed` at the next start, never resent.
[docs/design/approvals.md](docs/design/approvals.md) is the whole design: the page, the
binding, the lifecycle, enrolment, notification, audit.

## 5. Credentials

### 5.1 The secret type

```lean
structure Secret where
  private bytes : ByteArray
```

No `ToString`, no `Repr`, no `ToJson`. The only elimination is §5.3. This is not
a proof, it is a type — but it is the kind of type that makes the proof short.

### 5.2 Providers

A provider turns stored material into a live secret. The manifest names one:

| Provider | For |
| --- | --- |
| `static` | a PAT, an API key |
| `oauth2` | refresh-token flows, cached until expiry |
| `github-app` | installation tokens, minted per repository, ~1 h |
| `exec` | run a command, read the token from stdout |

A `github-app` credential finds its installation by `installation_id`, or by
looking it up on `owner`. An App is installed per account, and its tokens reach
only that account's repositories, so with `per_owner = true` the lookup is on
the owner of the repository the request is about instead, and `owner` is only
for a request about none (GraphQL), and for one about an owner the App is not
installed on, which is remembered for ten minutes and not asked about again.
Each owner's token is cached on its own. The owner is the first term of the first
resource fact, so a manifest whose resources are about several owners lists the
one to mint for first. A `repositories` narrowing names `owner/repo` entries
under `per_owner`, and a token is narrowed to the minting owner's.

`exec` is why "adding a provider costs a file, if `exec` will do" is in the
table: any credential you can obtain with a shell command needs no Lean. The
others exist because they are common enough to be worth caching and refreshing
properly.

Where the provider can mint a *narrower* upstream credential (a GitHub App
installation token scoped to one repository, an STS session with a policy), the
grant may ask it to, so the credential that leaves the building is already
attenuated even if the proxy is later bypassed. Defence in depth: the datalog is
the fine-grained control, the minted scope is the coarse one.

### 5.3 Injection and confinement

```toml
[credential]
provider = "static"
hosts    = ["github.com", "api.github.com", "codeload.github.com"]
strip    = ["cookie"]

# The scheme can depend on the host, and for GitHub it does: the git endpoints
# want HTTP basic authentication with the token as the password, the REST API
# wants `Authorization: Bearer`.  An injection with no `hosts` applies to all
# of them.
[[credential.inject]]
hosts    = ["github.com", "codeload.github.com"]
kind     = "basic"
template = "x-access-token:{{secret}}"

[[credential.inject]]
hosts    = ["api.github.com"]
kind     = "header"
name     = "Authorization"
template = "Bearer {{secret}}"
```

Sending the wrong one is not a subtle failure but it is an opaque one: GitHub
answers `invalid credentials` to a `Bearer` on a git endpoint, which reads like
a bad token.

`hosts` is a hard binding, checked again after every redirect. A redirect to a
host outside the list is followed, if at all, *without* the credential. This is
the rule that stops a crafted redirect from exfiltrating the token.

The signature of the only function that reads a secret:

```lean
def bind (r : AuthorizedRequest) (s : Secret) : Except BindError Model.Request
```

`AuthorizedRequest` has one constructor, private to `Kleis.Policy.Authorize` and
produced only on `allow`; `Secret` has a private field and lives in the same
module as `bind`, because `private` in Lean is per-module and putting the
elimination anywhere else would mean exposing the field. Forwarding a
credential without a decision is not a bug to be avoided by review; it is a
program that does not compile.

## 6. Interception

Three modes behind one `Interceptor` seam. The policy engine does not know which
is in use, and the choice is deployment, not architecture.

### 6.1 Rewrite (no TLS, ship this first)

`git config url."http://127.0.0.1:8080/gh/".insteadOf "https://github.com/"`.
The bearer types real URLs; git rewrites them. The proxy speaks plain HTTP on
the loopback and real TLS upstream. Works today with no TLS server, exercises
every other stage, and is genuinely adequate for `git`. Its limits are honest
ones: it depends on client config support, and `gh` needs `GH_HOST` gymnastics.

### 6.2 CONNECT with interception (the real thing)

`HTTPS_PROXY=http://127.0.0.1:8080`. On `CONNECT host:443` we mint a leaf
certificate for the SNI name from a local CA, terminate TLS, and open a properly
verified TLS connection upstream. `kleis setup` installs the CA where the tools
look — `http.sslCAInfo`, `GIT_SSL_CAINFO`, `SSL_CERT_FILE`, `NODE_EXTRA_CA_CERTS`
— and only there, never in the system store.

The CA and leaf minting can be pure Lean: `LeanBiscuit.Crypto` already has
Ed25519, secp256r1 and SHA-2, so what is missing is a DER writer and a small
X.509 profile. That is a contained, testable piece of work and it keeps the
certificate path inside the library that is already written to be verified.

The *transport* is the part Lean does not have. Plan: a `Kleis.Net.Stream`
interface with `read`/`write`/`close`, implemented by plain TCP and by a TLS
backend behind a small C FFI shim over OpenSSL — the shape `orchestra` already
uses for `UnixSocket.c` and `Signal.c`. Everything above `Stream` is testable
over plain sockets and provable without mentioning TLS at all. Writing TLS 1.3
in Lean is a fine future project and this interface is what would make it a drop-in.

### 6.3 Transparent

Netfilter redirect plus SNI, for sandboxes that must not be able to opt out.
Same code path as 6.2 minus the `CONNECT`.

### 6.4 Verifying the origin

The proxy's own TLS client verifies every origin, and where its trust store
comes from is not something to leave to the library.
`SSL_CTX_set_default_verify_paths` looks in the directory OpenSSL was compiled
with, and reports success whether or not that directory exists — which it does
not whenever the OpenSSL that got linked was built somewhere other than where
it runs.  A statically linked one from a package manager's store is exactly
that case, and the symptom is every upstream connection failing certificate
verification, which reads as a network problem rather than a configuration one.

So `Kleis.Net.resolveTrustStore` probes the usual distribution locations in
Lean, `upstream_ca_file` overrides it, and the daemon asks the context how many
certificates it actually loaded and refuses to start at zero.  `$SSL_CERT_FILE`
is deliberately not consulted: `kleis setup` exports it pointing at this proxy's
own CA, and a daemon started from such a shell would otherwise trust only
itself.

### 6.5 Modes that cannot work

A client that pins certificates cannot be intercepted, and pretending otherwise
would be a footgun. Such a client gets mode 6.1 or a coarse, connection-level
grant with no body inspection. The manifest says which modes a service supports.

## 7. Service manifests

One file per service, in `$KLEIS_HOME/config/services`. The complete example is
`examples/github.toml`; the shape is:

```toml
name  = "github"
hosts = ["github.com", "api.github.com", "codeload.github.com"]
modes = ["rewrite", "connect"]

max_body_facts = 512      # document-level settings go first -- see below

datalog = '''
ref_update($ref) <- body($p, $ref), ...      # §3.5, facts and rules only
'''

[credential]              # §5.3
[[credential.inject]]
[[decoder]]               # bind a media type to a decoder
[[route]]                 # §3.4
```

The ordering is not cosmetic. In TOML a key written after a `[[route]]` header
belongs to *that table*, so a `max_body_facts` at the bottom of the file
silently becomes a setting on the last route and the document-level default
stays where it was. Everything that belongs to the document goes above the
first header.

Manifests are data, pinned like any other dependency. A manifest can add facts
and rules, and it can *never* add a `check` or an `allow` — both are load
errors, not warnings, so a manifest that would escalate cannot sit in a
directory waiting for the right request. Only the grant decides. That asymmetry
is what makes it safe to install a manifest you did not write.

## 8. Streaming, responses and transforms

- Requests stream. The decoder sees a prefix; the decision is made before the
  body is relayed; the rest is copied through without buffering.
- Responses may be turned into facts (`response_status`, `response_header`,
  `response_body` with the same flattening) and checked. A check that fails
  after the request has gone upstream cannot un-send it, so response checks are
  for *disclosure* control, not for authorization — and the manifest must mark
  a route as `response_gated` to make the proxy buffer rather than stream.
- **Transforms** are the seam for "you may fetch, but you may only see branch
  X": rewriting the ref advertisement of `GET /info/refs`. Declarative, tiny,
  and deliberately postponed past v1, but the seam is placed now because
  retrofitting it into a streaming relay is painful.

## 9. State

### 9.1 What is stored

Flat files under a data dir, `0600`, in the style of `orchestra`, behind a
`Store` interface so a database can replace it later:

- **credentials** — encrypted at rest; key from the OS keyring, a passphrase, or
  a key file.
- **grants** — name, credential, service, datalog source, max token lifetime.
- **issued tokens** — revocation ids, label, expiry, issuing grant. Not the
  token; we do not need it and should not have it.
- **revocations** — an append-only set of revocation ids.

### 9.2 Root keys

The service is the biscuit root. The root private key is generated on first run
and never leaves the host. `rootKeyId` is set so the key can be rotated with
both keys live during the overlap.

### 9.3 Audit

One append-only record per decision, hash-chained with SHA-256 (already in
`LeanBiscuit.Crypto`): timestamp, revocation ids, service, route, the *complete*
fact set, the manifest and grant versions, the matched policy index, the
upstream status. Because authorization is pure and total, an audit record
replays to the same decision — "why was this allowed" is a question with an
answer, offline, months later.

Secrets never enter the log; the record names the credential, never its value.

## 10. Properties worth verifying

The point of doing this in Lean rather than in Go is that some of these become
theorems rather than intentions.

1. **Fail-closed, structurally.** `Credential.bind` takes an
   `AuthorizedRequest`, whose only constructor is private to the authorizer,
   and `Proxy.sendUpstream` is only ever reached with what `bind` returned.
   Enforced by the type checker, not by review.
2. **Credential confinement.** `Secret` is eliminated only by `bind`, and `bind`
   requires `r.host ∈ manifest.credential.hosts`. Statement: no execution
   forwards secret bytes to a host outside that list — including after redirects.
3. **Attenuation is monotone.** If `t'` is `t` with blocks appended, then for
   every request `r`, `authorize t' r = allow → authorize t r = allow`. This is
   the property the whole offline-attenuation story rests on, it follows from
   biscuit's evaluation order, and `lean-biscuit` being pure, total and
   `sorry`-free is what makes it stateable at all.
4. **Manifests cannot escalate.** Installing a manifest never turns a `deny`
   into an `allow`: manifests contribute only facts and rules, and the appended
   `deny if true` is last. Provable by induction over the policy list.
5. **Extraction is faithful.** For every decoder, the flattened `body` facts
   agree with the decoded value at every path — a round-trip property, checked
   per decoder, ideally proved for `json`.
6. **Determinism.** Authorization is a pure function of (token, facts, grant,
   manifest). Hence §9.3 replays.

1, 2 and 6 are design constraints to be honoured from the first commit; 3 and 4
are the theorems worth actually proving; 5 is a property test that can grow into
a proof for the formats that deserve one.

## 11. Module layout

```
Kleis/Util/{Bytes,Str,Json,Toml,Base64}   text, bytes, and the two config formats
Kleis/Crypto/{ChaCha20,Poly1305,Aead}     credential encryption at rest
Kleis/Http/{Message,Reader,Writer,Chunked}
Kleis/Model/Request                       the normalized request
Kleis/Wire/{Decoder,Json,Form,Git,Registry,Exec}
Kleis/Facts/{Primitive,Flatten,Route}
Kleis/Service/{Manifest,Registry}
Kleis/Policy/{Externs,Grant,Authorize,Select}
Kleis/WebAuthn/{Cbor,StrictJson,Base64Url,Cose,AuthenticatorData,ClientData,Assertion,Registration}
                                          relying-party checks, adapted from pyle
Kleis/Approval/{Binding,Held,Store}       what a tap approves, held requests, keys
Kleis/Credential/{Secret,Store,Provider}
Kleis/Token/{Issue,Revocation}
Kleis/Net/{Stream,Resolve,Socket,Tls,TlsStream,ClientHello,Client}
Kleis/Ca/{Der,X509,Mint}                  the local certificate authority
Kleis/{Dirs,Store,Config,Audit}
Kleis/Proxy/{Context,Body,Forward,Admin,Approvals,ApprovalPage,Session,Listener}
Kleis/Cli                                 `kleis`
ffi/{Tls,Net}.c                          OpenSSL, and getaddrinfo
```

About eight and a half thousand lines of Lean and three hundred of C, against
one dependency: `lean-biscuit`.

Everything from `Kleis/Util` through `Kleis/Policy` is pure and total — no `IO`,
no `partial` — which is what §10.6 rests on. The `partial` definitions are all
under `Kleis/Net` and `Kleis/Proxy`, where the loops genuinely do not terminate:
an accept loop has no measure that decreases.

The binaries are split the way `orchestra` splits `orchestra` and `orchestrad`:
`kleisd` holds the credentials and is the only process that ever decrypts one;
`kleis` is everything a person types, and can be run by anybody.

The C is the smallest surface that could work. `Tls.c` is a byte transform over
two memory BIOs — it never sees a socket, so everything above `Kleis.Net.Stream`
is testable over plain buffers, and a TLS implementation in Lean would drop in
without a line changing elsewhere. `Net.c` is `getaddrinfo`, which Lean's
networking does not have.

## 12. Worked example: push only to `dev/*`

**Manifest** (`services/github.toml`), written once, by anyone:

```toml
name  = "github"
hosts = ["github.com", "api.github.com", "codeload.github.com"]

[credential]
provider = "github-app"
hosts    = ["github.com", "api.github.com", "codeload.github.com"]
[[credential.inject]]
kind     = "header"
name     = "Authorization"
template = "Bearer {{secret}}"

[[decoder]]
media   = ["application/x-git-receive-pack-request"]
decoder = "git-receive-pack"

[[route]]
match = "POST github.com /{owner}/{repo%.git}/git-receive-pack"
emit  = ['operation("push")', 'repository($owner, $repo)']

[[route]]
match = "GET github.com /{owner}/{repo%.git}/info/refs"
capture = { service = "query:service" }
emit  = ['operation("discover")', 'repository($owner, $repo)',
         'discover_service($service)']

[[route]]
match = "PUT api.github.com /repos/{owner}/{repo}/pulls/{number:int}/merge"
emit  = ['operation("merge_pr")', 'repository($owner, $repo)', 'pull_request($number)']

datalog = """
ref_update($ref) <-
  body($p, $ref), $p.length() == 3, $p.get(0) == "updates", $p.get(2) == "ref";
force_push($ref) <-
  body($p, true), $p.length() == 3, $p.get(0) == "updates", $p.get(2) == "force";
"""
```

**Grant** (`examples/ci-dev.toml`), written by the owner.  `examples/` also has
`read-only`, which clones and reads and cannot write, and `pr-approver`, which
may approve pull requests on one repository and do nothing else:

```
credential   = "github/chrisflav"
max_lifetime = "24h"
datalog = """
// A push is two requests: the ref advertisement, then the pack.  Allowing only
// `operation("push")` refuses the first, and the push never starts.
allowed_operation("push") <- operation("push");
allowed_operation("discover") <-
  operation("discover"), discover_service("git-receive-pack");

check if allowed_operation($x);
check if repository("chrisflav", $r), ["kleis", "lean-biscuit"].contains($r);

// `reject if`, not `check all`.  Both catch the mixed push -- one good ref must
// not carry a bad one through -- but `check all` also requires at least one
// match, so it would refuse the ref advertisement, which carries no ref
// updates at all.
reject if ref_update($ref), !$ref.starts_with("refs/heads/dev/");
reject if deletes_ref($any);

allow if grant("ci-dev");
"""
```

The mixed push is the case that matters: a push carrying ten ref updates must
have *every* one inside `dev/`, not merely one. Getting that wrong is the
classic hole in this kind of gateway. The first attempt at this file used
`check all` for it, which is correct about the mixed push and refuses the ref
advertisement — so the push failed before it began. That is why §4.3 exists.

**Token**, issued by `kleis token issue --grant ci-dev --ttl 8h`, authority block:

```
grant("ci-dev");
bearer("ci@build-07");
check if time($t), $t < 2026-08-29T05:00:00Z;
```

**Attenuation**, by the bearer, offline, with no server involved:

```
$ kleis token attenuate --check 'check if repository("chrisflav", "kleis")'
```

**Request.** `git push origin dev/feature`. Git asks for the ref advertisement
first, which `allowed_operation("discover")` covers. Then it POSTs the pack.
The proxy emits `request_method("POST")`, `request_host("github.com")`, the
segments, and — from the first 178 bytes of a request whose packfile follows
them — `body(["updates", 0, "ref"], "refs/heads/dev/feature")`. The route emits
`operation("push")` and `repository("chrisflav", "kleis")`. Every check passes,
`allow if grant("ci-dev")` matches, the credential is attached, and the packfile
streams through without ever being buffered.

`git push origin main` produces `ref_update("refs/heads/main")`, the `reject if`
fires, and the bearer gets `403` — the packfile is never relayed. When the
refusal lands on the ref advertisement, git prints the quoted check as a
`remote:` message; when it lands on the POST, git prints only the status, and
the reason is in the response's `X-Kleis-Request-Id` and in the audit log.

All of the above is what `scripts/integration.sh` actually runs, against a real
`git` and a real daemon, in both interception modes.

## 13. What is built

M1 through M4 of the original plan are implemented and exercised by
`scripts/integration.sh` against a real `git` and a real daemon.

| | State |
| --- | --- |
| Rewrite mode (§6.1) | done |
| `CONNECT` interception (§6.2) | done — local CA, per-SNI leaves, TLS both sides |
| Transparent mode (§6.3) | not implemented; the same code path minus `CONNECT` |
| Decoders: `json`, `graphql`, `form`, `multipart`, `git-receive-pack`, `git-upload-pack` | done; a binding may be limited to a route, and cover `type/*`; `refuse` makes the bodies of a media type undecodable, and so refused; `refuse_keys` refuses a body with one of the named top-level keys |
| `exec` decoder | done — a CSV service with a four-line Python decoder is in the tests |
| Primitive facts, body flattening, routes, manifest rules (§3) | done |
| Grants, checks, policies, externs, revocation (§4) | done |
| `Secret`, host confinement, injection (§5) | done |
| Providers: `static`, `exec`, `oauth2`, `github-app` | done; `github-app` signs its own JWT from the App's PEM key |
| Credential routing by resource and by grant rules, anonymous fallback (§4.6) | done |
| Facts remembered from successful requests (§4.6a) | done |
| Several grants per token | done |
| Issuers: `/.kleis/v1/tokens` and `/revoke` (§4.7) | done |
| Passthrough for hosts no manifest claims | done: blind, audited tunnels, opt-in per host pattern |
| Reload on change | done: revocations, manifests, grants, credentials |
| Token issue / attenuate / inspect / revoke (§9) | done |
| Hash-chained audit log with `kleis audit verify` (§9.3) | done |
| Approvals: `approve if`, held requests, WebAuthn approval page, exactly-once execution (§4.9) | done; approving a class of requests for a time span is not |
| Streaming request and response relay (§8) | done |
| Response facts and transforms (§8) | **not implemented**; `response_gated` is parsed and the seam is in place |
| Connection reuse | done: client keep-alive, pooled origin connections retried once if dead |
| The proofs (§10.3, §10.4, §10.5) | **not attempted**; see below |

The cryptography is checked against published vectors — RFC 8439 for
ChaCha20-Poly1305, RFC 7914 for PBKDF2 — and every certificate the CA mints is
read back by OpenSSL, which is what verifies the hand-written DER.

### What the properties of §10 actually stand on

1. **Fail-closed** and 2. **credential confinement** are *enforced by types*, as
   designed: `Policy.AuthorizedRequest` has a private constructor, and
   `Credential.bind` is the only elimination of `Secret` that reaches a
   request. Neither is a proof; both are compile errors.  A held request is
   the same: `PendingRequest.release` is the only way to an `AuthorizedRequest`
   from one, and it wants an `Approval.Confirmed`, whose constructor is private
   to the module that verifies assertions.  The assertion checks themselves
   carry pyle's soundness theorems (`verifyAssertion_sound`,
   `verifyRegistration_sound`).
3. **Attenuation is monotone** and 4. **manifests cannot escalate** are
   **tested, not proved**. A manifest containing a `check` or a `policy` is a
   load error, and the tests exercise a parent token, an attenuation of it, and
   a request each way — but the general statement is not formalised.
5. **Extraction is faithful** is tested per decoder, not proved.
6. **Determinism** holds by construction: everything from `Kleis.Model` through
   `Kleis.Policy` is pure and total, with no `IO` and no `partial`. The `partial`
   definitions are all in the daemon layer, where the loops genuinely do not
   terminate.

Proving 3 and 4 is the remaining piece of the original plan, and the code is
arranged for it: the decision is a pure function of its inputs.

## 14. Still to do

**Response transforms.** The seam is placed — a route may declare itself
`response_gated`, and `Manifest.gatesResponse` reports it — but nothing acts on
it yet. This is what "you may fetch, but only see branch X" needs, and it means
rewriting the ref advertisement of `GET /info/refs`.

**Transparent interception.** Netfilter redirect plus SNI, for sandboxes that
must not be able to opt out. The open question below about identity is the
reason it is not done rather than the plumbing.

**`git+ssh`.** The same policy engine over a different transport, with the proxy
as an SSH server holding the real key. Large, separate, and the fact vocabulary
is deliberately neutral enough to accept it later.

## 15. Open questions

- **Where does the biscuit come from in mode 6.3?** Transparent interception has
  no `CONNECT` to carry `Proxy-Authorization`. Per-uid or per-namespace binding
  is the obvious answer and it makes the sandbox story stronger, but it means
  identity is ambient rather than presented.
- **Are body facts the right cap?** `maxBodyFacts` trades expressiveness for a
  bounded world. A large JSON body that is *mostly* irrelevant will truncate;
  manifests may need to declare which body paths to flatten, at the cost of one
  more thing in the manifest.
- **Third-party blocks.** Biscuit supports blocks signed by another key, so a
  service could attest facts about the bearer (a CI system vouching for the
  commit being pushed). Attractive and entirely out of scope for v1, but the
  authorizer should not close the door on it.
- **`git+ssh`.** The same policy engine over a different transport, with the
  proxy as an SSH server holding the real key. Large, separate, and worth
  keeping the fact vocabulary neutral enough to accept later.
- **Idempotency of retries.** A client retrying a `merge_pr` after a timeout is
  authorized twice. Deduplicating on a request id is easy; deciding whether that
  is our job is not.
