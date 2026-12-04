# The mail extension

Mail through kleis: reading, filing and sending, with the mailbox's password never in the
sandbox.

Mail is not HTTP, and kleis is an HTTP proxy. So this extension brings two programs:

* **kleis-mail-gateway** (`kleis-mail-gateway.py`, image `ghcr.io/chrisflav/kleis-mail`) — a
  small HTTP service that speaks IMAP and SMTP on a request's behalf. It holds no credential and
  knows no server: each request carries the whole account in an `X-Kleis-Mail-Account` header,
  which kleis adds after stripping any copy the client sent. Reached without kleis it does
  nothing.
* **kleis-mail** (`kleis-mail`) — the command-line client an agent uses. kleis hands it to the
  sandbox as a setup file (`~/.local/bin/kleis-mail`); it needs only Python 3.

## Running it

The gateway must be reachable by kleisd as `kleis-mail:8025`, and by nothing a sandbox can
route to. With Docker, put both on one network:

```sh
docker network create kleis
docker run -d --name kleis-mail --network kleis --network-alias kleis-mail \
  --read-only --cap-drop ALL ghcr.io/chrisflav/kleis-mail:<rev>
docker run -d --name kleis --network kleis … ghcr.io/chrisflav/kleis:<rev>
```

and enable the extension in `config.toml`: `extensions = ["mail", …]`.

## An account

The secret is one line of JSON:

```json
{"user": "alice@example.org", "password": "…",
 "imap": "imap.example.org:993", "smtp": "smtp.example.org:587"}
```

IMAP is implicit TLS. SMTP is implicit TLS on 465 and STARTTLS on any other port. An optional
`"from"` sends mail from another address than `user`. Declare it like any credential:

```toml
# config/credentials/mail-alice.toml
name        = "mail/alice"
service     = "mail"
secret_file = "/run/secrets/mail-alice"
```

and give a spec access:

```
spec secretary
  max_ttl 24h
  account mail/alice
    allow read, flag, move, attach
    allow send where recipient all ends_with "@example.org"
```

`attach` lets the token stage files for the mail it sends. A token without it cannot stage
files, so its `send` sends text -- unless it is handed the id of a file another token staged
on the same account (see below).

Mail to anybody else can be held for the owner's yes rather than refused: add `approve send`
below the `allow send` line, and a send the `allow` line does not admit waits for a tap on a
security key on kleis's approval page, which shows its recipients, subject, text and
attachment ids ([docs/design/approvals.md](../../docs/design/approvals.md)). The client is told
`403` with the approval id; the gateway keeps a staged file for an hour, so a mail with
attachments must be approved within it.

## The vocabulary

| operation | group | what |
| --- | --- | --- |
| `list_mailboxes` | `read` | `GET /mailboxes` |
| `list_messages` | `read` | `GET /mailboxes/{mailbox}/messages` |
| `read_message` | `read` | a message, its raw form, an attachment |
| `set_flags` | `flag` | `POST …/{uid}/flags` |
| `move_message` | `move` | `POST …/{uid}/move` |
| `send` | | `POST /send` |
| `attach` | | `POST /attachments` (stage a file for `send`), `DELETE /attachments/{id}` |

Fields: `recipient` (several values: every address in `to`, `cc` and `bcc`), `mailbox`,
`move_target`.

Nothing deletes. A message can be moved to the trash, which a person can take back out.

## What is checked where

kleis reads the recipients out of the body (`recipient(a)` once per address), so a spec can
bound who mail goes to. The gateway accepts `to`, `cc` and `bcc` only as arrays of bare,
lower-case addresses, so that what kleis read is exactly what is sent. A body kleis could not
decode is not sent: `allow send` requires at least one recipient it read. The body is read up
to kleis's decode limit (64 KiB by default), which bounds the size of the JSON `/send` takes.

## Attachments

A file cannot travel inside `/send`: kleis reads that body in full, to know every recipient,
and only up to its decode limit. So it goes in two steps, and `kleis-mail send --attach FILE`
does both:

1. `POST /attachments?filename=report.pdf&type=application/pdf`, the file's bytes as the body,
   sent as `application/octet-stream`. The manifest binds no decoder to this route, so kleis
   relays the bytes without reading them into facts -- they decide nothing, and they stay out of
   the audit log. (Sent as a type kleis does decode, such as JSON, a body that is not one is
   refused as undecodable.) The operation is `attach`. The gateway answers with an `id`.
2. `POST /send` with `"attachments": ["<id>", …]`. Recipients are read and checked exactly as
   without attachments: a spec that bounds whom mail goes to bounds where its files go.

A staged file is kept per mail account: the gateway keys it by the account kleis attached, so a
token spending another account cannot name it, but every token spending the same account can --
the id, 128 random bits, is the secret. kleis's policy cannot tell a `/send` that names files
from one that does not (one request is one operation), so what `attach` bounds is who may
*stage*; ids do appear in the audit log of the `/send` that names them. Give two specs the same
account only if you mean them to share it.

A file is used up by the message that sends it (taken under a lock, so two sends naming it do
not both send it, and put back if SMTP fails), can be dropped with `DELETE /attachments/{id}`
(`kleis-mail` does this when a send is refused), and expires after an hour. Limits: 20 MiB a
file; 20 files and 40 MiB staged per account; 200 MiB across the gateway. A message names each
file once. Types that are structure rather than a file (`message/*`, `multipart/*`) are attached
as `application/octet-stream`. The gateway keeps staged files in memory, so restarting it drops
them.
