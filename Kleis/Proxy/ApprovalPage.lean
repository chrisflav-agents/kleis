import Kleis.Config
import Kleis.Approval.Held
import Kleis.Util.ReturnUrl
import LeanBiscuit.Util.Time

/-!
# The approver's pages

Two pages, served by kleisd itself with no external resources: the page an approver opens for
a held request, and the page a key is enrolled on.  Each is one HTML document with its script
inline, allowed by a nonce in the `Content-Security-Policy` and by nothing else.

Everything on the approval page that comes from the request is HTML-escaped — a recipient, a
subject, a header a bearer chose — because what is shown is what the approver decides on, and
a request able to rewrite the page around it could show one thing and be another.  The data the
script needs (the id, the challenges, the registered keys) is hexadecimal or base64url and is
put in a JSON block the script reads, never into the script itself.

A page opened with an accepted `return` URL (`Kleis.ReturnUrl`) carries a "Back to …" link to
it; once a tap is decided, the answer to the post names the URL with the outcome, and the script
goes there.
-/

namespace Kleis
namespace Proxy

open LeanBiscuit

/-- The user handle every approver key is created with.  kleis has one approver role, not
accounts; who approved is the key's enrolled name. -/
def enrolUserHandle : Bytes := Bytes.ofString "kleis-approver"

/-- Escape text for HTML. -/
def htmlEscape (s : String) : String :=
  s.foldl (fun acc c => acc ++ match c with
    | '&' => "&amp;" | '<' => "&lt;" | '>' => "&gt;" | '"' => "&quot;" | '\'' => "&#39;"
    | c => c.toString) ""

/-- JSON for a `<script type="application/json">` block: `<` written as `<`, so that
nothing in it can end the block. -/
def scriptJson (j : Json) : String := (Json.render j).replace "<" "\\u003c"

/-- A time, as an approver reads it. -/
def showTime (t : Nat) : String := (Time.formatRfc3339 t).getD (toString t)

/-- The style both pages share. -/
def pageStyle : String := "
body { font: 15px/1.45 system-ui, sans-serif; max-width: 52rem; margin: 2rem auto; padding: 0 1rem; color: #1b1b1b; }
h1 { font-size: 1.3rem; }
table { border-collapse: collapse; width: 100%; margin: 1rem 0; }
th { text-align: left; vertical-align: top; padding: .35rem .8rem .35rem 0; white-space: nowrap; color: #555; font-weight: 600; }
td { padding: .35rem 0; }
pre { margin: 0; white-space: pre-wrap; word-break: break-word; font: 13px/1.4 ui-monospace, monospace; background: #f4f4f4; padding: .4rem .5rem; border-radius: 4px; }
.meta td, .meta th { font-size: 13px; }
button { font-size: 1rem; padding: .6rem 1.2rem; margin-right: .8rem; border-radius: 6px; border: 1px solid #888; cursor: pointer; }
#approve { background: #1d6b2c; color: white; border-color: #1d6b2c; }
#deny { background: #fff; color: #8a1c1c; border-color: #8a1c1c; }
#status { margin-top: 1rem; font-weight: 600; }
pre + pre { margin-top: 2px; }
.hidden { background: #ffd84d; color: #6a2a00; border: 1px solid #b07800; border-radius: 3px; padding: 0 2px; font-weight: 700; }
.warn { background: #fde8e8; border-left: 4px solid #a11; padding: .5rem .8rem; }
tr.warn th { color: #a11; }
.state { display: inline-block; padding: .1rem .5rem; border-radius: 4px; background: #eee; }
"

/-- The script's helpers: base64url both ways. -/
def scriptHelpers : String := "
const b64u = s => Uint8Array.from(atob(s.replace(/-/g, '+').replace(/_/g, '/') + '==='.slice((s.length + 3) % 4)), c => c.charCodeAt(0));
const enc = buf => btoa(String.fromCharCode(...new Uint8Array(buf))).replace(/\\+/g, '-').replace(/\\//g, '_').replace(/=+$/, '');
const say = t => { document.getElementById('status').textContent = t; };
"

/-- A page, from its title, body and script. -/
def htmlPage (nonce title body script : String) : String :=
  s!"<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">\
    <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\
    <title>{htmlEscape title}</title><style>{pageStyle}</style></head>\n<body>\n{body}\n\
    {if script.isEmpty then "" else s!"<script nonce=\"{nonce}\">{scriptHelpers}{script}</script>"}\n\
    </body></html>\n"

/-- The "Back to …" link, to an accepted return URL. -/
def backLink (url : String) : String :=
  s!"<p><a id=\"back\" href=\"{htmlEscape url}\">Back to {htmlEscape (ReturnUrl.label url)}</a></p>"

/-- What an unknown approval id gets. -/
def notFoundPage (nonce : String) (returnTo : Option String := none) : String :=
  htmlPage nonce "kleis: no such approval" (s!"<h1>No such approval</h1><p>The link is wrong, \
    or the approval was never made.</p>" ++ (returnTo.map backLink).getD "") ""

/-- The script of the approval page. -/
def approvalScript : String := "
const d = JSON.parse(document.getElementById('data').textContent);
async function act(action) {
  for (const b of document.querySelectorAll('button')) b.disabled = true;
  say('Touch your security key to ' + action + '…');
  try {
    const cred = await navigator.credentials.get({ publicKey: {
      challenge: b64u(d.challenges[action]), rpId: d.rpId, timeout: 120000,
      userVerification: d.uv ? 'required' : 'discouraged',
      allowCredentials: d.keys.map(k => ({ type: 'public-key', id: b64u(k) })) } });
    const r = cred.response;
    say('Checking…');
    const res = await fetch(location.pathname + location.search, { method: 'POST',
      headers: { 'content-type': 'application/json' },
      body: JSON.stringify({ action, credential_id: enc(cred.rawId),
        client_data: enc(r.clientDataJSON), authenticator_data: enc(r.authenticatorData),
        signature: enc(r.signature), user_handle: r.userHandle ? enc(r.userHandle) : null }) });
    const j = await res.json();
    if (j.return_to && !j.return_to.startsWith('https://')) delete j.return_to;
    const back = document.getElementById('back');
    if (j.return_to && back) back.href = j.return_to;
    if (!res.ok) { say('Refused: ' + j.error); if (j.status && j.status !== 'pending') return; for (const b of document.querySelectorAll('button')) b.disabled = false; return; }
    let text = 'Done: the request is ' + j.status + '.';
    if (j.result && j.result.status) text += ' The origin answered ' + j.result.status + '.';
    if (j.result && j.result.error) text += ' ' + j.result.error;
    if (j.return_to) {
      say(text + ' Going back…');
      setTimeout(() => location.assign(j.return_to), 1500);
    } else say(text);
  } catch (e) {
    say('Not done: ' + e);
    for (const b of document.querySelectorAll('button')) b.disabled = false;
  }
}
document.getElementById('approve')?.addEventListener('click', () => act('approve'));
document.getElementById('deny')?.addEventListener('click', () => act('deny'));
"

/-- Text for HTML, every hidden character (`Approval.hiddenChar`) shown highlighted by its code
point. -/
def visibleHtml (s : String) (multiline : Bool) : String :=
  String.join ((Approval.visiblePieces s multiline).map fun (hidden, t) =>
    if hidden then s!"<span class=\"hidden\">{t}</span>" else htmlEscape t)

/-- One line of a summary.  Each entry is a block of its own, so that one entry can never look
like two, nor two like one. -/
def summaryRow (l : Approval.Line) : String :=
  let entries := String.join (l.entries.map fun e =>
    s!"<pre>{visibleHtml e l.multiline}</pre>")
  s!"<tr{if l.warning then " class=\"warn\"" else ""}><th>{visibleHtml l.label false}</th>\
    <td>{entries}</td></tr>"

/-- The token that made a held request, as its page shows it (`Proxy.askingTokenOf`). -/
structure AskingToken where
  /-- The revocation id it is listed under (`kleis token list`), or, with no record of it, its
  last revocation id. -/
  id : String
  /-- When it was issued, from its record; `none` without one. -/
  issued : Option Nat := none
  /-- Why it no longer works (`Approval.Meta.ownTokenDead?`), if it does not. -/
  dead : Option String := none
  deriving Inhabited

/-- How the token that made a request is shown: which it is, when it was issued, and whether it
still works. -/
def AskingToken.describe (t : AskingToken) : String :=
  let issued := match t.issued with
    | some at_ => s!", issued {showTime at_}"
    | none => " (no issue record)"
  let state := match t.dead with
    | some why => s!"; no longer valid: {why}"
    | none => ""
  s!"{t.id}{issued}{state}"

/-- The page an approver opens for a held request.  `asker` is the token that made it
(`Proxy.askingTokenOf`): shown among the details, and, for a pending request bound to its
identity whose token is revoked or expired, said above the buttons — approved, the request is
decided as the identity's current token would decide it. -/
def approvalPageHtml (config : Config) (h : Approval.Held) (approvers : List Approval.Approver)
    (nonce : String) (returnTo : Option String := none) (asker : Option AskingToken := none) :
    String :=
  let lines := h.summary
  let summary := String.join (lines.map summaryRow)
  let warnings :=
    (if lines.any (·.warning) then
      ["<p class=\"warn\"><strong>The body is not text.</strong> What it says cannot be shown \
        here; only its size, its hash and its first bytes are. Approve it only if you know what \
        those bytes are.</p>"] else []) ++
    (if lines.any (·.hasHidden) then
      ["<p class=\"warn\"><strong>This request contains invisible or control characters.</strong> \
        Each is shown <span class=\"hidden\">highlighted</span> by its code point, where it \
        stands; what is sent has the character itself.</p>"] else [])
  let details := String.join ([
      ("approval", h.id), ("status", h.status.name), ("service", h.service),
      ("grant", s!"{h.grant} (policy {h.policy})"),
      ("credential", h.credential.getD "(none)"),
      ("bearer", h.bearer), ("from", h.clientIp), ("held", showTime h.created),
      ("expires", showTime h.expires), ("request digest", h.digest)] ++
      (match h.decidedBy, h.decidedAt with
        | some who, some at_ => [("decided", s!"{who}, {showTime at_}")]
        | _, _ => []) ++
      (asker.map fun t => ("token", t.describe)).toList ++
      (match h.result with
        | some r => [("result", (match r.status with
            | some s => s!"the origin answered {s}" | none => "not sent") ++
            (match r.error with | some e => s!": {e}" | none => ""))]
        | none => [])
    |>.map fun (l, v) => s!"<tr><th>{htmlEscape l}</th><td>{htmlEscape v}</td></tr>")
  let pending := h.status == .pending
  -- Pending with its token dead is a request bound to an identity that still has a valid token:
  -- any other is withdrawn before it is shown (`Proxy.current`).
  let rotated := match pending, h.identity, asker.bind (·.dead) with
    | true, some _, some why =>
      s!"<p class=\"warn\"><strong>The token that made this request is no longer valid</strong> \
        ({htmlEscape why}). Approved, the request is decided as the current token of the same \
        identity — the same bearer, grants and facts — would decide it, under the grant as it is \
        now, and it is not sent if that refuses it.</p>"
    | _, _, _ => ""
  let digest := (Bytes.ofHex? h.digest).getD ByteArray.empty
  let data : Json := .obj [
    ("id", .str h.id), ("rpId", .str config.approvalRpId),
    ("uv", .bool config.approvals.requireUserVerification),
    ("keys", .arr (approvers.map fun a => .str (Base64.encodeUrl a.credentialId))),
    ("challenges", .obj [
      ("approve", .str (Base64.encodeUrl (Approval.challenge h.id .approve digest))),
      ("deny", .str (Base64.encodeUrl (Approval.challenge h.id .deny digest)))])]
  let actions :=
    if !pending then
      -- Withdrawn because its token is dead, or approved and not sent: the reason
      -- (`Approval.tokenRevoked`, `Approval.identityGone`, a refusal) is said.
      let why := match h.status, h.result.bind (·.error) with
        | .withdrawn, some e | .failed, some e => s!": {htmlEscape e}"
        | _, _ => ""
      s!"<p>This request is <span class=\"state\">{h.status.name}</span>{why}; there is nothing to decide.</p>"
    else if approvers.isEmpty then
      "<p><strong>No key is enrolled to approve.</strong> Run <code>kleis approver enrol --name …</code> \
      on the daemon's host and open the link it prints.</p>"
    else
      "<p>Approving sends exactly the request above, once. Your security key signs a challenge \
      computed from these bytes; a tap here approves nothing else.</p>\
      <button id=\"approve\">Approve with security key</button>\
      <button id=\"deny\">Deny with security key</button><div id=\"status\"></div>"
  -- Back with the outcome once there is one; back as it stands while it is pending.
  let back := match returnTo with
    | some url => backLink (if pending then url else ReturnUrl.withOutcome url h.id h.status.name)
    | none => ""
  let body := s!"<h1>Approve this request?</h1>\n\
    <p>An agent's request was held by the grant <strong>{htmlEscape h.grant}</strong> until a person \
    approves it. It has not been sent.</p>\n\
    {String.join warnings}<table>{summary}</table>\n{rotated}{actions}\n{back}\n<h2>Details</h2>\n<table class=\"meta\">{details}</table>\n\
    <script type=\"application/json\" id=\"data\">{scriptJson data}</script>"
  htmlPage nonce s!"kleis: approve {h.request.method} {h.request.authority}{h.request.path}?" body
    (if pending && !approvers.isEmpty then approvalScript else "")

/-- The script of the enrolment page.  The challenge is computed here from the code exactly as
`Approval.enrolChallenge` computes it: SHA-256 over the length-prefixed domain tag and code. -/
def enrolScript : String := "
const d = JSON.parse(document.getElementById('data').textContent);
const code = decodeURIComponent(location.hash.slice(1));
const utf8 = s => new TextEncoder().encode(s);
function field(bytes) {
  const out = new Uint8Array(8 + bytes.length);
  let n = bytes.length;
  for (let i = 7; i >= 0; i--) { out[i] = n % 256; n = Math.floor(n / 256); }
  out.set(bytes, 8);
  return out;
}
async function enrol() {
  if (!code) { say('This link has no enrolment code; use the link `kleis approver enrol` printed.'); return; }
  document.getElementById('enrol').disabled = true;
  const a = field(utf8('kleis enrol v1')), b = field(utf8(code));
  const joined = new Uint8Array(a.length + b.length); joined.set(a); joined.set(b, a.length);
  const challenge = new Uint8Array(await crypto.subtle.digest('SHA-256', joined));
  say('Touch your security key…');
  try {
    const cred = await navigator.credentials.create({ publicKey: {
      challenge, rp: { id: d.rpId, name: 'kleis approvals' },
      user: { id: b64u(d.userHandle), name: 'kleis approver', displayName: 'kleis approver' },
      pubKeyCredParams: [{ type: 'public-key', alg: -7 }, { type: 'public-key', alg: -8 }],
      authenticatorSelection: { authenticatorAttachment: 'cross-platform', residentKey: 'discouraged',
        userVerification: d.uv ? 'required' : 'discouraged' },
      excludeCredentials: d.keys.map(k => ({ type: 'public-key', id: b64u(k) })),
      attestation: 'none', timeout: 120000 } });
    const r = cred.response;
    const res = await fetch(location.pathname, { method: 'POST',
      headers: { 'content-type': 'application/json' },
      body: JSON.stringify({ code, client_data: enc(r.clientDataJSON),
        attestation_object: enc(r.attestationObject),
        transports: r.getTransports ? r.getTransports() : [] }) });
    const j = await res.json();
    say(res.ok ? ('Enrolled as ' + j.enrolled + ' (key ' + j.key.slice(0, 16) + '…).') : ('Refused: ' + j.error));
  } catch (e) {
    say('Not enrolled: ' + e);
    document.getElementById('enrol').disabled = false;
  }
}
document.getElementById('enrol').addEventListener('click', enrol);
"

/-- The enrolment page. -/
def enrolPage (config : Config) (keys : List Approval.Approver) (nonce : String) : String :=
  let data : Json := .obj [
    ("rpId", .str config.approvalRpId), ("uv", .bool config.approvals.requireUserVerification),
    ("userHandle", .str (Base64.encodeUrl enrolUserHandle)),
    ("keys", .arr (keys.map fun a => .str (Base64.encodeUrl a.credentialId)))]
  let body := s!"<h1>Enrol a security key</h1>\n\
    <p>The key enrolled here may approve requests that kleis holds for approval \
    (relying party <code>{htmlEscape config.approvalRpId}</code>). The enrolment code in this link \
    works once.</p>\n\
    <button id=\"enrol\">Enrol security key</button><div id=\"status\"></div>\n\
    <script type=\"application/json\" id=\"data\">{scriptJson data}</script>"
  htmlPage nonce "kleis: enrol a security key" body enrolScript

end Proxy
end Kleis
