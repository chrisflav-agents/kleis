# Approvals: requests that wait for a person's yes

*Tracked as taxis #613.*

Some requests are fine in principle but should go out only after the owner has said yes to
*this one*: mail to people outside the household, anything sent in the owner's name, calendar
changes other than new events, payments, bookings, accepting invitations, a post on somebody
else's Zulip.  Until now a grant could only allow such a request or refuse it, and an agent
"asking first" was a promise in a prompt.  An **approval rule** makes it a property of the
proxy: the request is held, nothing is sent, and it is sent — once, exactly as it was held —
when the owner taps a hardware security key on a page that shows what it is.

## 1. The rule effect

A grant's datalog may end a policy with `approve` where it would say `allow`:

```
approve if operation("send");
allow if operation("read");
```

Policies are tried in order, as ever, and the first that matches decides.  `approve if` that
matches, with every check passing, decides **approve**: the request is neither forwarded nor
refused, but held.  Everything a check refuses is refused before any policy is reached, so an
approval never lets through what an `allow` in the same place would not have.

Biscuit has two policy kinds, and its parser knows only those.  `Policy.rewriteApprovals` reads
the grant's datalog statement by statement, skipping strings and comments (a comment does not
start a statement; only `;` does), and rewrites every statement that begins `approve if` (padded
to the same length, so errors keep their offsets).  Which policies are approvals is then read
from biscuit's own parse, not from that scan (`Policy.approvalPolicies`): the datalog is parsed
twice, once with every `approve` written `allow` and once written `deny`, and the approvals are
exactly the policies whose kind differs between the two.  A rewritten statement that is not a
policy changes no policy's kind, and an `approve` the scan missed is left as it is and does not
parse, so nothing the scan gets wrong can turn an `approve` into an `allow`.  The scan's own
count of policies and approvals must agree with the parse all the same; a grant on which they
disagree is refused, not guessed at.  To biscuit an approval is an `allow`; `Policy.run` turns
an `allow` at a recorded index into `Decision.approve`.  The decision is therefore exactly as
pure, replayable and order-sensitive as any other.

When a token names several grants, the first that **decides** — allows or approves — speaks for
the request (`Policy.choose`).  A later grant that would have allowed it outright is not asked:
the grant the token puts first wanted a person's yes.

### In a spec

```
account mail/christian
  allow read, flag, move, attach
  allow send where recipient all ends_with "@merten.dev"
  approve send
```

An `approve` line admits like an `allow` line, and what it admits is held.  An `allow` line wins
where both admit, so the account above sends mail within the domain at once and holds the rest.
The `all` condition is the subtle part: on its own it compiles to a `reject` (datalog cannot say
"every"), which would refuse the mixed send outright before the `approve` line could hold it.
Where an `approve` line shares the operations, the condition compiles instead to a pair of
policies ahead of the `allow`: `approve if held(…), <a value fails>` and `deny if <a value
fails>` — a failing value is held if an `approve` line admits the request, refused if none
does, and never sent by the `allow` line.  A spec with no `approve` line compiles exactly as
before.

A token's card says, for an `approve` line, that each request is held until a person approves
it, and where to poll.

## 2. Holding a request

On an `approve` decision, `Proxy.hold`:

1. reads the **whole** body (`Proxy.readRest`), up to `approvals.max_body` (10 MiB) — the tap
   approves every byte, so every byte must be kept.  A chunked body longer than the decoder's
   prefix cannot be put back together and is refused (413); send it with a `Content-Length`;
2. stores the request — method, scheme, host, port, path and query, every header kleis would
   forward, the body — with the token, its identity (§5), the deciding grant and policy, and the
   request's **digest** (§4), as `$data/approvals/<id>.json`, owner-only.  `Proxy-Authorization`,
   `X-Kleis-Token` and the client's own `Authorization` are not kept;
3. tells somebody (§6), and audits it;
4. answers the bearer **`403`**, with `X-Kleis-Approval: <id>`, `X-Kleis-Approval-Status`,
   `X-Kleis-Approval-Poll` and a body saying the request was not sent, its id, digest and expiry,
   and where to poll.

Why 403 and not 202: kleis is transparent, and a client that does not know about approvals —
`gh`, `git`, a script — would read a 2xx as the origin's answer and report success for a mail
that was never sent.  403 is kleis's convention for "not forwarded", fails closed for every
client, and carries the id for the clients that do know.

The same bearer sending the same bytes again while the first is pending gets the first approval
back, so a client that retries on the 403 does not multiply approvals.  "The same bearer" is the
token that made it, an attenuation of it, or another unattenuated token of its identity (§5),
never a sibling.

Held requests are bounded.  At most `approvals.max_pending` (32) wait for a decision at once for
one token and everything derived or attenuated from it — counted by the authority block, since a
bearer can attenuate its own token as often as it likes — and, separately, for one identity,
whose requests outlive each of its tokens and would otherwise add up over its rotations; past
either a request is refused with 429, not held.  A record that is done with — decided, withdrawn or expired — is deleted
`approvals.retention` (7 days) after it was decided or expired, and the deletion audited
(`purged`).  Beside each record is a small `<id>.meta` with its status, times, owner and digest,
so that holding, listing and purging read only those, never the requests and their bodies.

The id is 16 random bytes.  It is the only handle on the approval page (§3), so it is told only
to the bearer that made the request and to whatever the notification goes to.

## 3. The approval page

`GET /.kleis/approve/<id>` is served by kleisd itself and needs no token: a browser cannot
present one, and the tap is what authenticates.  It shows a summary rendered from the stored
request and nothing else — method, host, path, query, every header that is sent except those
that only frame the message (`content-length`, `transfer-encoding`, `connection` and the like,
compared without regard to case), and the body: a JSON object field by field (for mail: `to`,
`cc`, `bcc`, `subject`, `text`, `attachments`), text as text — every value HTML-escaped.  It
hides nothing that is sent:

- a body that is not UTF-8 is flagged at the top of the page, with its size, SHA-256 and first
  512 bytes in hexadecimal;
- control characters, bidirectional overrides and isolates, zero-width and other invisible
  characters, variation selectors and tags are shown, highlighted, by their code point
  (`U+202E`) where they stand, and the page says the request contains them;
- each element of a list (a mail's recipients) and each query parameter is a block of its own,
  and a line break inside one is shown as `U+000A`, so one entry cannot pass for two.  Then the grant, the
bearer, the credential it would spend, the expiry, the digest, and two buttons: *Approve with
security key*, *Deny with security key*.

The page carries `Content-Security-Policy: default-src 'none'; script-src 'nonce-…'; …;
frame-ancestors 'none'`, `X-Frame-Options: DENY`, `Cache-Control: no-store`, `no-referrer`.
Framing matters here more than usual: a page whose buttons can be overlaid is a page whose tap
can be stolen.  The data the script needs is hex or base64url, in a JSON block, never in the
script.

A button runs `navigator.credentials.get` with the challenge of §4 for that action, the
enrolled keys as `allowCredentials`, and posts the assertion to `POST /.kleis/approve/<id>`.

**Going back.**  Something that lists held requests for the approver — an inbox — may link to
`/.kleis/approve/<id>?return=<url>`, the URL percent-encoded.  The page takes the URL only if
its origin is listed in `approvals.return_origins` (§9), compared exactly: `https` written
`https://`, no userinfo, a host name or address and a port (`:443` the same as none), and no
space, control character, backslash or non-ASCII character anywhere.  Anything else —
another origin, `http`, `javascript:`, `//host`, a relative path — is ignored, and so is every
URL when the list is empty, as it is by default: the page never sends a browser somewhere a
link's author chose (`Kleis.ReturnUrl`).

A page with an accepted URL carries a *Back to <host>* link to it, the fragment of the URL
dropped.  For a request already decided, withdrawn or expired, the link carries the outcome as
a fragment: `<url>#approval=<id>:<status>`, the status as in §5 (`executed`, `failed`,
`denied`, `withdrawn`, `expired`).  The script posts the tap to the page's own path and query,
so the `return` parameter travels with the post, and the post's handler reads and checks it
again from its own target — never from the body.  An answer that says where the record stands
(200, or 409 for one decided meanwhile) then names `return_to`, the URL with the outcome; the
script shows the result, points the link there, and after a tap that decided goes there on its
own a moment later.  Enrolment is not part of this: its link comes from the operator's
`kleis approver enrol`, not from an inbox.

WebAuthn runs only in a secure context and binds every assertion to the page's origin, so the
page must be reached at the origin kleis is configured with — `approvals.origin`, e.g.
`https://kleis.example.org` behind a reverse proxy that terminates TLS and forwards
`/.kleis/approve/` and `/.kleis/enrol` to kleisd; by default `http://localhost:<port>`, for an
approver at the daemon's host or through an SSH tunnel.

**Who can read the page.**  Anyone with the link: the id is the only thing protecting it, so the
page — the whole request, a mail's recipients and text — is as private as the link is.  The link
goes to the bearer and to the notification command, and nowhere else; a notification channel
that others can read shows them the requests too.  Reading the page approves nothing — that
takes a tap with an enrolled key — but a refused tap can be posted by anyone with the link, so
refused taps are audited at most 20 a minute, and the ones past that are counted in the next.

## 4. What a tap is bound to

```
digest    = SHA-256( "kleis held request v1" ‖ method ‖ scheme ‖ host ‖ port ‖ target
                     ‖ #headers ‖ (name ‖ value)* ‖ body ‖ complete )
challenge = SHA-256( "kleis approval v1" ‖ action ‖ id ‖ digest )
```

every field length-prefixed (eight bytes, big-endian), so no two requests write the same bytes
(`Approval.canonical`).  The challenge binds three things:

- **the digest**: the tap approves these bytes and no others.  An assertion over request A has
  A's challenge; request B's challenge differs, and the signature does not verify for it;
- **the id**: two identical mails held twice are two approvals, and a tap for one is not a tap
  for the other;
- **the action**: a denial is not replayable as an approval.

`Approval.confirm` checks an assertion against the enrolled keys with the full relying-party
verification of `WebAuthn.verifyAssertion` (ported from pyle, with its soundness theorem): the
credential is enrolled, the client data is a `webauthn.get` with this challenge from the
configured origin and not from a cross-origin frame, the authenticator data is scoped to the
configured relying-party id, **user presence** is set (and user verification, if
`approvals.require_user_verification` — off by default, so a touch is enough and a stolen key
needs no PIN), backup eligibility is unchanged, the ES256 or EdDSA
signature verifies (`lean-biscuit`'s P-256 and Ed25519), and the signature counter moved
forward.  What it returns is an `Approval.Confirmed`, whose constructor is private: nothing else
can make one.

And the authorizer will not hand over a held request without one.  An `approve` decision carries
a `Policy.PendingRequest` — private constructor, private field — and the only way from it to the
`AuthorizedRequest` that `Credential.bind` needs is `PendingRequest.release`, which takes a
`Confirmed`, requires it to say `approve`, and requires its digest to equal the digest of the
request the decision is about.  Forwarding a held request without a verified tap over its bytes
is, like forwarding a request without a decision, a program that does not compile.

## 5. After the tap

```
pending ──tap: approve──▶ approved ──sent──▶ executed   (the origin's answer kept)
   │                         └──────────────▶ failed     (refused when decided again, or
   │                                                       the origin could not be reached)
   ├──tap: deny────────────▶ denied
   ├──the bearer withdraws─▶ withdrawn
   ├──no valid token left ──▶ withdrawn  (the reason in `result.error`)
   │  to send it with
   ├──its token revoked ────▶ withdrawn  (`… revoked as compromised: <reason>`)
   │  as compromised
   └──ttl passes───────────▶ expired
```

1. The assertion is verified (§4) against the digest computed again from the stored request —
   not the one written beside it.
2. The record moves from `pending` to `approved` under one process-wide lock
   (`Approval.transition`), and only from `pending`: a second tap, a racing tap, a tap after a
   denial, a withdrawal or the expiry, all read something other than `pending` and are refused
   (409).  `approved` is written before anything is sent.
3. The stored request is **decided again**, from scratch, as `forward` would decide it now: the
   token as it is — or, once that token is revoked or expired, the identity's current token, as
   below (no valid token of the identity: not sent) — the grant as it is (changed to refuse it:
   not sent), the time now.  The decision must be `approve` — then `release` (§4) — or `allow`.
4. The credential is attached by the same `attachCredential` as `forward`'s, the request is sent
   once on a fresh connection with its whole body and a `Content-Length`, and the answer is kept,
   up to `approvals.max_result` (1 MiB).  A 2xx remembers what the route asks to remember
   (`on_success`), as `forward` does.
5. The record becomes `executed` with the status, headers and body, or `failed` with why.

**Exactly once.**  Nothing moves a record out of `pending` twice, and the move is written before
the send.  A daemon that stops between `approved` and the answer leaves the record `approved`;
on its next start (`Approval.recoverInterrupted`) it is marked `failed` with the reason —
whether the origin acted on it is unknown, and saying so is better than sending it twice.

**Expiry** is lazy: a pending record past `approvals.ttl` (24 h) is marked `expired`, and
audited, the first time anything looks at it — however many tokens of its identity are valid.

**The token that made it, on the page.**  The page names the token that held the request — the
revocation id `kleis token list` shows, and when it was issued — and, when that token is revoked
or expired and the request waits for the identity, says so above the buttons: approved, the
request is decided as the identity's current token would decide it, under the grant as it is
then.

**Bound to the identity, not the token.**  A bearer's token is replaced — rotated — often, the
old one revoked, and an approver may not tap within one token's lifetime: the operations
identity's tokens live a few hours, and a request held late in one would otherwise die with it.
So a request held by a token with an *identity* (below: an unattenuated token whose bearer was
named) is bound to the identity and to the grant that held it.  It waits until its own expiry,
`approvals.ttl`, while any token of the identity is valid; whether one is, kleis reads from what
it issued: every token it mints is recorded with its identity (`$data/issued/<id>.json`, and
`$data/issued/identities/<identity>` lists them), and the identity has a valid token while one of
those is neither revoked nor past its expiry (`Token.liveRecordOf?`).  Each token issued rewrites
its identity's list without the tokens already past their expiry or revoked, so the list holds
the tokens that may still be valid and does not grow with every rotation.

When it is approved and the token that held it is still valid, it is decided with that token.
Once that token is revoked or expired, it is decided as the identity's current token would decide
it: the stored token's authority block — every fact, grant, rule and check — without its expiry
check (`Token.withoutExpiry`), which is exactly what the identity is the digest of, so any token
of the identity decides alike; against the revocations in force now less the stored token's own,
which is set aside since a token of the identity was found valid against them all; and with the
facts the current token remembered (`on_success`).  A token of another identity never speaks for it: the record's
identity must be the stored token's own, or it is not sent.  The grant is the one the record
names, as it is now — narrowed since to refuse the request, it is not sent.  And the approver has
approved exactly what is sent: the tap is over the digest of the stored request (§4), which no
part of this changes.

The expiry is `approvals.ttl`, 24 hours unless configured, the same as before.  Before, a request
was in effect bound to its token's lifetime as well — withdrawn once the token expired or was
revoked, whichever came first — which for a token of a few hours was the real limit.  It is now
the ttl alone for a request bound to an identity.  It is not made the shorter of the two, which
would put back what this is for, nor longer: a held request waits for a person, and after a day
the asker had better ask again.

**A request that can never be sent does not wait.**  Once no token could send it — for a request
bound to an identity, once no token of the identity is valid: every one revoked or expired; for
one whose token has no identity, once that token is revoked or past its own expiry — step 3 would
refuse it.  So it is not left `pending` for the rest of its ttl, to be shown to an approver,
copied into an inbox, and fail when tapped: it becomes `withdrawn`, with `this request's token has
been revoked` (or `… has expired`) as its result's error — followed, for one bound to an
identity, by `, and no other token of the same identity is valid` — and an audited `withdrawn`
event.  The daemon does this when it sees the revocation — `POST /.kleis/v1/revoke`, a change to
the revocation list on disk (`kleis token revoke`), its own start — and, for whatever that misses,
the first time anything looks at the record: the page, a tap, the bearer's API, the next hold.
The page shows the reason and offers no tap; a tap is refused (409) with it.  An issuer that
rotates a token should therefore issue the new one before it revokes the old: revoked first, the
identity has no valid token for that moment, and what it held is withdrawn.  If the identity
loses its last valid token between the tap and the send, the request is `failed`, with the same
reason, and not sent.  `kleis approval list` shows such a record as `withdrawn`, with the reason,
as soon as the token is on the list; it writes nothing (only the daemon writes records), and the
daemon writes it down the next time it looks.  `withdrawn` rather than a status of its own, so
that whatever already reads the statuses — an inbox that mirrors pending requests — takes it for
what it is: done, and nobody's to decide.

**Withdrawn is final.**  A request once `withdrawn` stays so: a token issued later to the same
bearer with the same grants and facts — the identity made again after all its tokens were
revoked — does not bring it back, and the same bytes sent with the new token are a new request,
held and approved afresh.  What is final is the record, written when the daemon looked: one that
nothing has looked at since the identity's last token *expired* (no revocation, so nothing told
the daemon) is still `pending`, and a token of the identity issued before anything looks has it
wait on, as across a rotation that came late.  The same holds for a revocation in the few
seconds before the daemon sees it — `POST /.kleis/v1/revoke` at once, a `kleis token revoke` on
its next look at the list, one made while it was stopped when it starts — so a token issued to
the identity in that moment keeps the request waiting, as if it had been issued first.

**Revoked as compromised.**  Revoking a token for rotation leaves what it held to the identity,
which is what a rotation needs and the wrong thing for a token that was stolen: whoever holds it
may have asked for those requests, and a valid token of the identity would have them decided as
the identity's own.  So a token may be revoked *as compromised*, with a reason —
`kleis token revoke <id> --compromised --reason "…"`, or `"compromised": true` and a `"reason"`
on `POST /.kleis/v1/revoke`.  Its revocation ids are listed, with the reason, in
`$data/compromised` (`Token.revokeCompromised`) as well as revoked, and every request it held —
it, or any attenuation of it, since the list is checked against every block's id — is withdrawn
with `this request's token has been revoked as compromised: <reason>`, whichever other token of
its identity is valid.  One already approved and being decided again is not sent, with the same
reason.  A `"reason"` without `"compromised": true` is refused with 400, not taken for a
compromise.  Revoked as compromised again with another reason, the reasons are kept together in
the order given, joined with `; `: the same reason is kept once, the placeholder
`revoked as compromised` (no reason given) is replaced by a real one, and the whole is cut at
1000 characters.  Before a request is sent the revocation list is read again, after the decision
and the credential, and a token revoked as compromised (or otherwise dead) in the meantime stops
it; a list that cannot be read fails the request rather than sending it.  The daemon watches `$data/compromised` as it watches the revocation list, so a token
revoked for rotation and found compromised later may be revoked again as compromised and what it
left waiting is withdrawn then.  Use it whenever the token may have been in other hands — a lost
laptop, a token in a log or a screenshot, a job that ran code it should not have; the other
tokens of the identity are not revoked by it, and should be if they may have been exposed too.

A token issued before identities were recorded has no record of its identity, and is not found
as the identity's valid token; a request it held waits while it is itself valid, and after that
while a token of its identity issued since is.

The bearer polls `GET /.kleis/v1/approvals/<id>` with its token (or lists `GET
/.kleis/v1/approvals`), and may withdraw a pending one with `DELETE`.  Only the token that made
the request — or an attenuation of it — sees it; to any other it does not exist (404).  Whose a
request is is the whole list of the token's revocation ids, one per block: a caller's list must
start with it.  The authority block alone would not do, since tokens derived from one parent
through `/.kleis/v1/derive` share it, and one task must not see, read the answer to, or withdraw
another's requests.

**Earlier tokens of the same identity.**  A bearer's token is replaced — rotated — often, and the
old one revoked; what the old one asked for must not be lost to the bearer, who would otherwise
never see it withdrawn or decided.  So an unattenuated token (a single block) also sees, and may
withdraw, the requests made by any other unattenuated token of the same *identity*: the SHA-256
of its authority block — every fact (bearer, grants, specs, `issuer`, `issued_by`, every fact an
issuer stated), every rule and every check but the expiry (`Token.identityOf?`).  Tokens issued
alike at different times share it; a token for another bearer, other specs or grants, other
facts or other narrowing checks does not, and gets 404 as before.

Same identity has to mean same principal, and nothing in an authority block is unique to one
except the bearer's name, as whoever issued the token chose it.  So only a token whose bearer was
*named* has an identity.  When the bearer is left out, kleis fills in a default — `unnamed` for
`kleis token issue`, `<issuer>:unnamed` for `POST /.kleis/v1/tokens` and spec-based `POST
/.kleis/v1/derive` — and an issuer that mints one token per job that way gives every job with
the same grants and facts the same authority block: different principals, which must not read
each other's requests or withdraw them.  A token with such a bearer (`Token.defaultBearer`; a
bearer spelled that way on purpose counts the same) has no identity and is matched by the prefix
rule alone.  Tokens issued by an issuer (`issued_by`) take part like any other when the bearer is
named, which is what an orchestrator rotating a job's token needs; **an issuer must give each
principal a bearer of its own** — two jobs given the same bearer are, to kleis, one principal.

And as defence in depth, a caller that sees a request only by identity — not as the token that
made it, nor an attenuation of it — is told where it stands, not what came back: the answer's
`result` has the origin's status and the error, without the headers and body (which may carry
whatever the origin returned to the earlier token).  Attenuated tokens take no part
on either side: a token derived from another shares its parent's authority block, and is still a
task of its own — its parent and siblings do not see its requests, nor it theirs, beyond the
prefix rule above.  The alternative — carrying pending requests over to the new token when it is
issued — would need kleis to know which token replaces which, which it is not told; and it would
move requests between tokens, where this only widens who may look.  The answer:

```json
{"id": "…", "status": "executed", "method": "POST", "url": "http://kleis-mail:8025/send",
 "digest": "…", "decided_by": "christian-yubikey", "decided_at": 1764870000,
 "result": {"status": 200, "headers": [["content-type", "application/json"]],
            "body": "<base64>", "body_text": "{\"sent\": true}", "truncated": false}}
```

## 6. Telling the approver

Every held request is logged by kleisd:

```
kleis: approval 3f…a1 pending until 1764956400: POST kleis-mail/send (mail, grant secretary/mail/christian, bearer agent-7) — https://kleis.example.org/.kleis/approve/3f…a1
```

and, if `approvals.notify` names a command, that command is run with a JSON description on
standard input — `id`, `url` (the page), `method`, `host`, `path`, `service`, `grant`, `bearer`,
`expires`, `summary` — for something that sends the link on: a Zulip bot, angelia.  The link is
all it sends.  There is no approving by chat message: a message proves nothing about who sent
it, and a tap does.

## 7. Keys

Keys are enrolled with a one-time link that only the operator can make, on the daemon's host:

```sh
kleis approver enrol --name christian-yubikey        # valid 15 minutes, once
# Open this link in a browser with the security key at hand …:
#   https://kleis.example.org/.kleis/enrol#4b1f…
```

The code is in the URL's fragment, so it reaches no server log.  The page computes the
registration challenge from it (`SHA-256("kleis enrol v1" ‖ code)`, as `Approval.enrolChallenge`
does), runs `navigator.credentials.create` (`attestation: "none"`, ES256 or EdDSA, cross-platform,
no resident key) and posts the result with the code.  kleisd verifies the registration
(`WebAuthn.verifyRegistration`: type, challenge, origin, relying party, user presence, an
attested credential with an offered algorithm), consumes the code, and stores the key in
`$data/approvers.json` under the name.  The attestation statement is not verified: kleis asks for
none, and a key is trusted because the code was the operator's, not because the authenticator
vouched for its make.

Enrolling needs nothing but a code in `$data/approvals/enrol/`, and the keys are a file in
`$data`: whoever can write to kleis's data directory can enrol a key of their own, and approve.
That directory is the daemon's and the operator's alone.

A credential that is **backup-eligible** — a passkey synced through a cloud account — is refused
unless `approvals.allow_synced_keys`: an approval is a tap on a hardware key in the approver's
pocket.

```sh
kleis approver list
kleis approver remove christian-yubikey
kleis approval list [--all]          # what is held
kleis approval show <id>             # the summary, as the page shows it
```

The CLI reads; it never decides.  Approving and denying are done on the page, with a key.

## 8. Audit

Every event is a record in the hash-chained log, with an `approval` object beside the usual
fields — `id`, `event`, `digest`, and for a person's decision `by` (the key's enrolled name) and
`key` (its credential id):

| event | when |
| --- | --- |
| `held` | the request was held; the record has its facts and decision as any other |
| `held-again` | the same bearer sent the same bytes again while pending |
| `approved`, `denied` | a tap; who, with which key |
| `refused-tap` | a tap that did not verify, and why (at most 20 a minute) |
| `executed` | sent; the origin's status, the credential and its fingerprint |
| `failed` | approved and not sent (decided again and refused, no valid token of its identity left, the origin unreachable, the daemon stopped mid-send) |
| `withdrawn`, `expired` | the bearer withdrew it, or no valid token was left to send it with (the outcome says why); nobody decided in time |
| `purged` | the record was deleted after the retention period |
| `enrolled` | a key was enrolled, by name |

A record without an approval renders exactly as before, so old logs still verify.

## 9. Configuration

```toml
[approvals]
origin   = "https://kleis.example.org"    # where the page is, as the browser sees it
rp_id    = "kleis.example.org"            # default: the origin's host
ttl      = "24h"                          # how long a held request waits, whatever its token's lifetime (§5)
max_body   = 10485760
max_result = 1048576
max_pending = 32                          # waiting at once, per token and what is derived from it, and per identity
retention  = "7d"                         # how long a decided or expired record is kept
require_user_verification = false         # true: a PIN or fingerprint as well as a touch
allow_synced_keys = false
notify   = ["/usr/local/bin/kleis-notify-zulip"]
return_origins = ["https://inbox.example.org"]  # where the page may send the approver back (§3)
```

## 10. What is not done

- **Approving a class of requests for a time span** ("all mail to x@y for the next hour"). It
  would be a second kind of record, a fact the authorizer asserts while it holds, and a page
  that shows the class rather than the bytes; it did not fall out of this design, so it is left.
- **Attachments' contents.** A mail's `attachments` are ids of files staged earlier through
  `POST /attachments`; the page shows the ids, and the bytes are bound only through them (an
  id is the gateway's, random, and names one upload).  Showing the file names and sizes needs
  kleis to remember the staging responses, which it does not read.  And the gateway keeps a
  staged file for an hour: a mail with attachments approved later than that fails at the
  gateway (`failed`, with its answer), and must be staged and sent again.
- **Response transforms** are still not implemented (DESIGN §14), so the kept answer is the
  origin's, unfiltered, capped in size.
