#!/usr/bin/env bash
# End to end: a real `curl` and a real `git push` through a running daemon.
#
# Everything happens in a temporary KLEIS_HOME, against a local origin, over
# plain HTTP in rewrite mode -- so the test needs no certificate installed
# anywhere and touches nothing of the invoking user's.
set -uo pipefail

# `cd` is guarded everywhere below.  Without that, a `cd` into a directory a
# failed step never created leaves the script running in the repository it was
# launched from -- where the `git config` and `git commit` further down are
# then applied to somebody's real work.  This happened.
enter() { cd "$1" || { printf 'kleis-test: cannot enter %s\n' "$1" >&2; exit 1; }; }

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WORK="$(mktemp -d)"
export KLEIS_HOME="$WORK/home"
export KLEIS_STORE_KEY="$(printf '%064d' 7)"
KLEIS="$ROOT/.lake/build/bin/kleis"
KLEISD="$ROOT/.lake/build/bin/kleisd"

PASS=0; FAIL=0
ok()   { PASS=$((PASS+1)); printf '  ok   %s\n' "$1"; }
bad()  { FAIL=$((FAIL+1)); printf '  FAIL %s\n' "$1"; [ $# -gt 1 ] && printf '       %s\n' "$2"; }
check(){ if [ "$1" = "0" ]; then ok "$2"; else bad "$2" "${3:-}"; fi; }

cleanup() {
  [ -n "${DECL_PID:-}" ] && kill "$DECL_PID" 2>/dev/null
  [ -n "${KLEISD_PID:-}" ] && kill "$KLEISD_PID" 2>/dev/null
  [ -n "${ORIGIN_PID:-}" ] && kill "$ORIGIN_PID" 2>/dev/null
  [ -n "${TLS_ORIGIN_PID:-}" ] && kill "$TLS_ORIGIN_PID" 2>/dev/null
  [ -n "${KEEP_WORK:-}" ] && echo "work kept in $WORK" || rm -rf "$WORK"
}
trap cleanup EXIT

free_port() { python3 -c 'import socket;s=socket.socket();s.bind(("127.0.0.1",0));print(s.getsockname()[1]);s.close()'; }

ORIGIN_PORT="$(free_port)"
KLEIS_PORT="$(free_port)"

mkdir -p "$KLEIS_HOME/config/services" "$KLEIS_HOME/config/grants" "$WORK/repos"

# ---------------------------------------------------------------- the origin
git init --quiet --bare "$WORK/repos/demo.git"
git -C "$WORK/repos/demo.git" config http.receivepack true
python3 "$ROOT/scripts/origin.py" "$ORIGIN_PORT" "$WORK/repos" &
ORIGIN_PID=$!
for _ in $(seq 50); do
  curl -s -o /dev/null "http://127.0.0.1:$ORIGIN_PORT/echo" && break
  sleep 0.1
done

# ---------------------------------------------------------------- config
cat > "$KLEIS_HOME/config/config.toml" <<EOF
listen = "127.0.0.1:$KLEIS_PORT"
mode = "rewrite"

# The large fetch below: the smaller of this and the manifest's limit applies.
[limits]
max_decode_prefix = 262144
EOF

cat > "$KLEIS_HOME/config/services/demo.toml" <<'EOF'
name  = "demo"
hosts = ["127.0.0.1"]
modes = ["rewrite"]
# A fetch of many refs names each of them: a request of some 70 KiB and a few
# thousand facts (the large fetch below).
max_body_facts    = 8192
max_decode_prefix = 262144

datalog = '''
ref_update($ref) <-
  body($p, $ref), $p.length() == 3, $p.get(0) == "updates", $p.get(2) == "ref";
'''

[credential]
provider = "static"
hosts    = ["127.0.0.1"]
# The test origin speaks plain HTTP; a real service's credential never would.
allow_plaintext = true
strip    = ["cookie"]

[[credential.inject]]
kind     = "header"
name     = "Authorization"
template = "Bearer {{secret}}"

[[decoder]]
media   = ["application/x-git-receive-pack-request"]
decoder = "git-receive-pack"

[[decoder]]
media   = ["application/x-git-upload-pack-request"]
decoder = "git-upload-pack"

[[route]]
match = "POST 127.0.0.1 /{repo%.git}/git-receive-pack"
emit  = ['operation("push")', 'repository($repo)']

[[route]]
match = "GET 127.0.0.1 /{repo%.git}/info/refs"
capture = { service = "query:service" }
emit  = ['operation("discover")', 'repository($repo)', 'discover_service($service)']

[[route]]
match = "POST 127.0.0.1 /{repo%.git}/git-upload-pack"
emit  = ['operation("fetch")', 'repository($repo)']

[[route]]
match = "GET|POST 127.0.0.1 /echo"
emit  = ['operation("echo")']

[[route]]
match = "POST 127.0.0.1 /echo/make/{name}"
emit  = ['operation("make")', 'thing($name)']
on_success = ['made($name)']

[[route]]
match = "GET 127.0.0.1 /echo/thing/{name}"
emit  = ['operation("get_thing")', 'thing($name)']
EOF

cat > "$KLEIS_HOME/config/grants/dev.toml" <<'EOF'
name         = "dev-only"
service      = "demo"
credential   = "demo/token"
max_lifetime = "24h"

datalog = '''
allowed_operation("push") <- operation("push");
allowed_operation("discover") <-
  operation("discover"), discover_service("git-receive-pack");
check if allowed_operation($x);
reject if ref_update($ref), !$ref.starts_with("refs/heads/dev/");
allow if grant("dev-only");
'''
EOF

cat > "$KLEIS_HOME/config/grants/read.toml" <<'EOF'
name         = "read-only"
service      = "demo"
credential   = "demo/token"
max_lifetime = "1h"

datalog = '''
allowed_operation("discover") <-
  operation("discover"), discover_service("git-upload-pack");
// Keyed on what the decoder says the body is: a probe must read as the fetch it announces.
allowed_operation("fetch") <-
  operation("fetch"), body(["kind"], $k), ["upload-pack", "v2"].contains($k);
check if allowed_operation($x);
allow if grant("read-only");
'''
EOF

cat > "$KLEIS_HOME/config/grants/echo.toml" <<'EOF'
name         = "echo-only"
service      = "demo"
credential   = "demo/token"
max_lifetime = "1h"

datalog = '''
check if operation("echo");
allow if grant("echo-only");
'''
EOF

cat > "$KLEIS_HOME/config/grants/held.toml" <<'EOF'
name         = "held-echo"
service      = "demo"
credential   = "demo/token"
max_lifetime = "1h"

datalog = '''
check if operation("echo");
approve if grant("held-echo");
'''
EOF

echo "== configuration"
printf 'upstream-secret-42' | "$KLEIS" credential add demo/token --service demo --secret - >/dev/null
check $? "install a credential"
"$KLEISD" --check >/dev/null 2>&1
check $? "the daemon loads its configuration"

DEV_TOKEN="$("$KLEIS" token issue --grant dev-only --bearer ci@test --ttl 1h)"
check $? "issue a token for the push grant"
ECHO_TOKEN="$("$KLEIS" token issue --grant echo-only --bearer ci@test --ttl 1h)"
check $? "issue a token for the echo grant"
READ_TOKEN="$("$KLEIS" token issue --grant read-only --bearer ci@test --ttl 1h)"
check $? "issue a token for the read-only grant"
HELD_TOKEN="$("$KLEIS" token issue --grant held-echo --bearer agent@test --ttl 1h)"
check $? "issue a token for the grant that holds"

# ---------------------------------------------------------------- the daemon
"$KLEISD" > "$WORK/kleisd.log" 2>&1 &
KLEISD_PID=$!
for _ in $(seq 50); do
  curl -s -o /dev/null "http://127.0.0.1:$KLEIS_PORT/" && break
  sleep 0.1
done

BASE="http://127.0.0.1:$KLEIS_PORT/http/127.0.0.1:$ORIGIN_PORT"

echo
echo "== the credential"
OUT="$(curl -s -H "Proxy-Authorization: Bearer $ECHO_TOKEN" "$BASE/echo")"
echo "$OUT" | grep -q '"authorization": "Bearer upstream-secret-42"'
check $? "the origin receives the credential" "$OUT"
echo "$OUT" | grep -q 'proxy-authorization'
if [ $? -eq 0 ]; then bad "the biscuit is not forwarded upstream" "$OUT"; else ok "the biscuit is not forwarded upstream"; fi

# A client that sends its own Authorization must not have it reach the origin.
OUT="$(curl -s -H "Proxy-Authorization: Bearer $ECHO_TOKEN" -H "Authorization: Bearer client-supplied" "$BASE/echo")"
echo "$OUT" | grep -q 'client-supplied'
if [ $? -eq 0 ]; then bad "a client-supplied Authorization is replaced" "$OUT"; else ok "a client-supplied Authorization is replaced"; fi

echo
echo "== refusals"
CODE="$(curl -s -o "$WORK/body" -w '%{http_code}' "$BASE/echo")"
[ "$CODE" = "407" ]; check $? "no token gets 407" "got $CODE"
CODE="$(curl -s -o "$WORK/body" -w '%{http_code}' -H "Proxy-Authorization: Bearer not-a-token" "$BASE/echo")"
[ "$CODE" = "407" ]; check $? "a malformed token gets 407" "got $CODE"
# The echo grant only allows `operation("echo")`, so a git path is refused.
CODE="$(curl -s -o "$WORK/body" -w '%{http_code}' -H "Proxy-Authorization: Bearer $ECHO_TOKEN" "$BASE/demo.git/info/refs?service=git-upload-pack")"
[ "$CODE" = "403" ]; check $? "a request outside the grant gets 403" "got $CODE"
grep -q 'check if operation' "$WORK/body"
check $? "and the refusal quotes the failed check" "$(cat "$WORK/body")"

echo
echo "== approvals"
CODE="$(curl -s -D "$WORK/held-headers" -o "$WORK/held-body" -w '%{http_code}' \
  -H "Proxy-Authorization: Bearer $HELD_TOKEN" -H 'content-type: application/json' \
  -d '{"to": ["someone@example.org"], "subject": "<b>hello</b>"}' "$BASE/echo")"
[ "$CODE" = "403" ]; check $? "a request an approve policy matches is held, answered 403" "got $CODE"
grep -q 'has not been sent' "$WORK/held-body"
check $? "and the bearer is told it was not sent" "$(cat "$WORK/held-body")"
APPROVAL="$(tr -d '\r' < "$WORK/held-headers" | sed -n 's/^x-kleis-approval: //p')"
[ -n "$APPROVAL" ]; check $? "the answer names the approval" "$(cat "$WORK/held-headers")"
grep -q "approval $APPROVAL pending" "$WORK/kleisd.log"
check $? "the daemon logs a link to the approval page" "$(tail -5 "$WORK/kleisd.log")"
"$KLEIS" approval list | grep "$APPROVAL" > /dev/null
check $? "kleis approval list shows it"
OUT="$(curl -s -H "Proxy-Authorization: Bearer $HELD_TOKEN" "http://127.0.0.1:$KLEIS_PORT/.kleis/v1/approvals/$APPROVAL")"
echo "$OUT" | grep -q '"status": "pending"'
check $? "the bearer polls it: pending" "$OUT"
CODE="$(curl -s -o /dev/null -w '%{http_code}' -H "Proxy-Authorization: Bearer $ECHO_TOKEN" \
  "http://127.0.0.1:$KLEIS_PORT/.kleis/v1/approvals/$APPROVAL")"
[ "$CODE" = "404" ]; check $? "another bearer cannot see it" "got $CODE"
CODE="$(curl -s -D "$WORK/page-headers" -o "$WORK/page" -w '%{http_code}' \
  "http://127.0.0.1:$KLEIS_PORT/.kleis/approve/$APPROVAL")"
[ "$CODE" = "200" ] && grep -q 'someone@example.org' "$WORK/page" && grep -q '&lt;b&gt;hello' "$WORK/page"
check $? "the approval page needs no token and shows the request, escaped" "got $CODE"
grep -qi "frame-ancestors 'none'" "$WORK/page-headers"
check $? "and may not be framed" "$(cat "$WORK/page-headers")"
grep -q 'No key is enrolled' "$WORK/page"
check $? "with no key enrolled, it says how to enrol one"
CODE="$(curl -s -o "$WORK/tap" -w '%{http_code}' -H 'content-type: application/json' \
  -d '{"action": "approve", "credential_id": "AA", "client_data": "AA", "authenticator_data": "AA", "signature": "AA"}' \
  "http://127.0.0.1:$KLEIS_PORT/.kleis/approve/$APPROVAL")"
[ "$CODE" = "403" ]; check $? "a forged tap is refused" "got $CODE: $(cat "$WORK/tap")"
LINK="$("$KLEIS" approver enrol --name test-key | tail -1)"
echo "$LINK" | grep -q "/.kleis/enrol#"
check $? "kleis approver enrol prints a one-time link" "$LINK"
CODE="$(curl -s -o "$WORK/enrol" -w '%{http_code}' "http://127.0.0.1:$KLEIS_PORT/.kleis/enrol")"
[ "$CODE" = "200" ] && grep -q 'Enrol security key' "$WORK/enrol"
check $? "the enrolment page is served" "got $CODE"
OUT="$(curl -s -X DELETE -H "Proxy-Authorization: Bearer $HELD_TOKEN" "http://127.0.0.1:$KLEIS_PORT/.kleis/v1/approvals/$APPROVAL")"
echo "$OUT" | grep -q '"status": "withdrawn"'
check $? "the bearer withdraws it" "$OUT"
grep -q '"event": "withdrawn"' "$KLEIS_HOME/data/audit.log"
check $? "and the audit log records each step"

echo
echo "== a real git push"
export GIT_CONFIG_GLOBAL="$WORK/gitconfig"
export GIT_CONFIG_NOSYSTEM=1
git config --global user.email dev@test
git config --global user.name dev
git config --global protocol.version 2
git config --global "url.$BASE/.insteadOf" "http://127.0.0.1:$ORIGIN_PORT/"
git config --global http.extraHeader "Proxy-Authorization: Bearer $DEV_TOKEN"

git init --quiet "$WORK/clone"
enter "$WORK/clone"
git remote add origin "http://127.0.0.1:$ORIGIN_PORT/demo.git"
echo hello > file.txt
git add file.txt
git commit --quiet -m "first"

git branch -M dev/feature
git push --quiet origin dev/feature > "$WORK/push-dev.log" 2>&1
check $? "push to dev/feature succeeds" "$(cat "$WORK/push-dev.log")"
# The bare repo's HEAD still names a branch nothing was ever pushed to, so a
# clone of it would check out an empty tree.
git -C "$WORK/repos/demo.git" symbolic-ref HEAD refs/heads/dev/feature

# A pack larger than `http.postBuffer` (1 MiB by default, left alone here): git first
# sends a probe whose whole body is a flush packet, then the request chunked.  Random
# bytes, so that compression cannot bring the pack under the buffer.
git checkout --quiet -b dev/large
head -c 3145728 /dev/urandom > large.bin
git add large.bin
git commit --quiet -m "large"
GIT_TRACE_CURL="$WORK/push-large.trace" GIT_TRACE_CURL_NO_DATA=1 \
  git push origin dev/large > "$WORK/push-large.log" 2>&1
check $? "a push larger than http.postBuffer succeeds" "$(tail -5 "$WORK/push-large.log")"
grep -qi 'transfer-encoding: chunked' "$WORK/push-large.trace"
check $? "and git sent it chunked, after its probe"
[ "$(git -C "$WORK/repos/demo.git" rev-parse refs/heads/dev/large)" = "$(git rev-parse HEAD)" ]
check $? "and the large commit landed"
# The probe passes, but the chunked pack behind it is decided like any other push.
git push origin dev/large:refs/heads/large > "$WORK/push-large-main.log" 2>&1
if [ $? -ne 0 ]; then ok "a large push to a ref outside dev/ is refused"
else bad "a large push to a ref outside dev/ is refused" "it succeeded"; fi
grep -q '403' "$WORK/push-large-main.log"
check $? "and refused by the proxy" "$(tail -3 "$WORK/push-large-main.log")"
git checkout --quiet dev/feature

git branch -M main
git push origin main > "$WORK/push-main.log" 2>&1
if [ $? -ne 0 ]; then ok "push to main is refused"; else bad "push to main is refused" "it succeeded"; fi
# git surfaces a `remote:` message when the *discovery* is refused, but for the
# RPC POST it prints only the status.  The reason is in the response header's
# request id and in the audit log, which is where an operator looks.
grep -q '403' "$WORK/push-main.log"
check $? "and git reports the refusal" "$(cat "$WORK/push-main.log")"
grep -q 'refs/heads/dev/' "$KLEIS_HOME/data/audit.log"
check $? "and the audit log records the failed check"

# The mixed case: one good ref must not carry a bad one through.
git branch dev/second
git push origin dev/second main > "$WORK/push-mixed.log" 2>&1
if [ $? -ne 0 ]; then ok "a mixed push is refused"; else bad "a mixed push is refused" "it succeeded"; fi

enter "$ROOT"

echo
echo "== a real git clone with a read-only token"
git config --global --unset-all http.extraHeader
git config --global http.extraHeader "Proxy-Authorization: Bearer $READ_TOKEN"
rm -rf "$WORK/readclone"
git clone --quiet "http://127.0.0.1:$ORIGIN_PORT/demo.git" "$WORK/readclone" > "$WORK/clone.log" 2>&1
check $? "clone succeeds with a read-only token" "$(cat "$WORK/clone.log")"
[ -f "$WORK/readclone/file.txt" ]
check $? "and the working tree has the pushed file"

# The same token must not be able to write.
enter "$WORK/readclone"
git config user.email r@test
git config user.name r
echo more >> file.txt
git commit --quiet -am "should not land"
git push origin HEAD:refs/heads/dev/nope > "$WORK/readpush.log" 2>&1
if [ $? -ne 0 ]; then ok "and the same token cannot push"; else bad "and the same token cannot push" "it succeeded"; fi
# Refused by policy, not by git having nothing to send.
grep -q '403' "$WORK/readpush.log"
check $? "refused by the proxy rather than locally" "$(cat "$WORK/readpush.log")"
enter "$ROOT"

# A fetch request larger than `http.postBuffer` is probed like a large push.  git
# will not set the buffer below 64 KiB; 1400 refs, each wanted, make a request of
# some 70 KiB.
git init --quiet --bare "$WORK/repos/many.git"
for i in $(seq 1400); do
  printf 'commit refs/heads/b%s\ncommitter t <t@test> %s +0000\ndata 0\n\n' "$i" "$i"
done | git -C "$WORK/repos/many.git" fast-import --quiet
rm -rf "$WORK/manyclone"
GIT_TRACE_CURL="$WORK/fetch-large.trace" GIT_TRACE_CURL_NO_DATA=1 \
  git -c http.postBuffer=65536 clone --quiet --mirror \
  "http://127.0.0.1:$ORIGIN_PORT/many.git" "$WORK/manyclone" > "$WORK/fetch-large.log" 2>&1
check $? "a fetch larger than http.postBuffer succeeds" "$(tail -5 "$WORK/fetch-large.log")"
grep -qi 'transfer-encoding: chunked' "$WORK/fetch-large.trace"
check $? "and git sent it chunked, after its probe"
[ "$(git -C "$WORK/manyclone" for-each-ref refs/heads | wc -l)" -eq 1400 ]
check $? "and every ref arrived"

# ...while the push token cannot clone, which is the other half of the split.
git config --global --unset-all http.extraHeader
git config --global http.extraHeader "Proxy-Authorization: Bearer $DEV_TOKEN"
rm -rf "$WORK/devclone"
git clone --quiet "http://127.0.0.1:$ORIGIN_PORT/demo.git" "$WORK/devclone" > "$WORK/devclone.log" 2>&1
if [ $? -ne 0 ]; then ok "and a push-only token cannot clone"; else bad "and a push-only token cannot clone" "it succeeded"; fi
git config --global --unset-all http.extraHeader
git config --global http.extraHeader "Proxy-Authorization: Bearer $DEV_TOKEN"

echo
echo "== revocation"
REVOKE_TOKEN="$("$KLEIS" token issue --grant echo-only --bearer ci@revoke --ttl 1h)"
CODE="$(curl -s -o /dev/null -w '%{http_code}' -H "Proxy-Authorization: Bearer $REVOKE_TOKEN" "$BASE/echo")"
[ "$CODE" = "200" ]; check $? "a token that will be revoked works first" "got $CODE"
REV="$("$KLEIS" token inspect --token "$REVOKE_TOKEN" | sed -n '/revocation ids:/{n;p}' | tr -d ' ')"
"$KLEIS" token revoke "$REV" >/dev/null
check $? "revoke a token"
# The daemon notices the revocation list changed within its few-second poll.
for _ in $(seq 20); do
  CODE="$(curl -s -o "$WORK/body" -w '%{http_code}' -H "Proxy-Authorization: Bearer $REVOKE_TOKEN" "$BASE/echo")"
  [ "$CODE" = "403" ] && break
  sleep 0.5
done
[ "$CODE" = "403" ] && grep -q revoked "$WORK/body"; check $? "a revoked token is refused" "got $CODE: $(cat "$WORK/body")"

# Revoked as compromised: revoked, and listed with the reason.
STOLEN_TOKEN="$("$KLEIS" token issue --grant echo-only --bearer ci@stolen --ttl 1h)"
STOLEN_REV="$("$KLEIS" token inspect --token "$STOLEN_TOKEN" | sed -n '/revocation ids:/{n;p}' | tr -d ' ')"
OUT="$("$KLEIS" token revoke "$STOLEN_REV" --compromised --reason "left in a log")"
echo "$OUT" | grep -q 'as compromised (left in a log)'; check $? "revoke a token as compromised" "$OUT"
grep -q "^$STOLEN_REV	left in a log\$" "$KLEIS_HOME/data/compromised" && grep -qx "$STOLEN_REV" "$KLEIS_HOME/data/revoked"
check $? "it is revoked and listed as compromised, with the reason" "$(cat "$KLEIS_HOME/data/compromised" 2>&1)"
for _ in $(seq 20); do
  CODE="$(curl -s -o "$WORK/body" -w '%{http_code}' -H "Proxy-Authorization: Bearer $STOLEN_TOKEN" "$BASE/echo")"
  [ "$CODE" = "403" ] && break
  sleep 0.5
done
[ "$CODE" = "403" ]; check $? "a token revoked as compromised is refused" "got $CODE: $(cat "$WORK/body")"

echo
echo "== interception: real https URLs through CONNECT"
# A separate origin, over TLS, with a certificate of its own.  The proxy
# verifies it the way it would verify a real one; git verifies the proxy's
# minted leaf against the local CA.
TLS_PORT="$(free_port)"
TLS_KLEIS_PORT="$(free_port)"
openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:P-256 -nodes -days 1 \
  -keyout "$WORK/origin.key" -out "$WORK/origin.crt" \
  -subj "/CN=127.0.0.1" -addext "subjectAltName=IP:127.0.0.1,DNS:localhost" >/dev/null 2>&1
check $? "mint a certificate for the TLS origin"

git init --quiet --bare "$WORK/repos/tls.git"
git -C "$WORK/repos/tls.git" config http.receivepack true
python3 "$ROOT/scripts/origin.py" "$TLS_PORT" "$WORK/repos" "$WORK/origin.crt" "$WORK/origin.key" &
TLS_ORIGIN_PID=$!
sleep 1

cat > "$KLEIS_HOME/config/config.toml" <<EOF
listen = "127.0.0.1:$TLS_KLEIS_PORT"
mode = "connect"
upstream_ca_file = "$WORK/origin.crt"
EOF

kill "$KLEISD_PID" 2>/dev/null; wait "$KLEISD_PID" 2>/dev/null
"$KLEISD" > "$WORK/kleisd-tls.log" 2>&1 &
KLEISD_PID=$!
for _ in $(seq 50); do
  curl -s -o /dev/null "http://127.0.0.1:$TLS_KLEIS_PORT/" && break
  sleep 0.1
done

CA="$("$KLEIS" ca)"
check $? "the local CA is available"
TLS_TOKEN="$("$KLEIS" token issue --grant dev-only --bearer ci@tls --ttl 1h)"
TLS_ECHO_TOKEN="$("$KLEIS" token issue --grant echo-only --bearer ci@tls --ttl 1h)"

# curl, with real URLs, through the intercepting proxy.
OUT="$(curl -s --proxy "http://kleis:$TLS_ECHO_TOKEN@127.0.0.1:$TLS_KLEIS_PORT" \
  --proxy-basic --cacert "$CA" "https://127.0.0.1:$TLS_PORT/echo" 2>&1)"
echo "$OUT" | grep -q '"authorization": "Bearer upstream-secret-42"'
check $? "an intercepted https request carries the credential" "$OUT"

# and a real git push, over https, with the URL git was given untouched.
git config --global --unset-all "url.$BASE/.insteadOf" 2>/dev/null
git config --global --unset-all http.extraHeader 2>/dev/null
git config --global http.proxy "http://kleis:$TLS_TOKEN@127.0.0.1:$TLS_KLEIS_PORT"
git config --global http.proxyAuthMethod basic
git config --global http.sslCAInfo "$CA"

git init --quiet "$WORK/tlsclone"
enter "$WORK/tlsclone"
git remote add origin "https://127.0.0.1:$TLS_PORT/tls.git"
echo tls > file.txt
git add file.txt
git commit --quiet -m "over tls"
git branch -M dev/tls
git push origin dev/tls > "$WORK/push-tls.log" 2>&1
check $? "push over https through CONNECT succeeds" "$(cat "$WORK/push-tls.log")"

git branch -M main
git push origin main > "$WORK/push-tls-main.log" 2>&1
if [ $? -ne 0 ]; then ok "and main is still refused over https"; else bad "and main is still refused over https" "it succeeded"; fi
enter "$ROOT"

echo
echo "== connection reuse"
# Two requests in one curl: the second goes on the same connection to the
# proxy, through the same tunnel, when the first ended where its framing said.
OUT="$(curl -s -o /dev/null -o /dev/null --proxy "http://kleis:$TLS_ECHO_TOKEN@127.0.0.1:$TLS_KLEIS_PORT" \
  --proxy-basic --cacert "$CA" -w '%{num_connects}\n' \
  "https://127.0.0.1:$TLS_PORT/echo" "https://127.0.0.1:$TLS_PORT/echo" 2>&1)"
[ "$(echo "$OUT" | tail -1)" = "0" ]
check $? "a second request reuses the connection" "$OUT"

# A body sent with `Expect: 100-continue`, as git does for a large push: the
# origin's interim response must not be taken for the answer.
head -c 200000 /dev/zero | tr '\0' 'x' > "$WORK/big"
OUT="$(curl -s --proxy "http://kleis:$TLS_ECHO_TOKEN@127.0.0.1:$TLS_KLEIS_PORT" \
  --proxy-basic --cacert "$CA" -H "Expect: 100-continue" -H "Content-Type: application/octet-stream" \
  --data-binary @"$WORK/big" \
  -w '\n%{http_code}' "https://127.0.0.1:$TLS_PORT/echo" 2>&1)"
[ "$(echo "$OUT" | tail -1)" = "200" ] && echo "$OUT" | grep -q '"method": "POST"'
check $? "a request sent with Expect: 100-continue gets its real response" "$(echo "$OUT" | tail -c 300)"

echo
echo "== a GitHub App installed on several owners"
# A `per_owner` App credential looks its installation up on the owner of the
# repository a request is about, against a stand-in for GitHub's App API on the
# TLS origin, and remembers both the tokens and an owner it is not installed on.
openssl genrsa -out "$WORK/app.pem" 2048 >/dev/null 2>&1
mkdir -p "$KLEIS_HOME/config/credentials"
cat > "$KLEIS_HOME/config/services/ghapp.toml" <<'EOF2'
name      = "ghapp"
hosts     = ["localhost"]
resources = ["repository"]

[credential]
provider = "github-app"
hosts    = ["localhost"]

[[credential.inject]]
kind     = "header"
name     = "Authorization"
template = "Bearer {{secret}}"

[[route]]
match = "GET localhost /echo/repo/{owner}/{repo}"
emit  = ['operation("read")', 'repository($owner, $repo)']

[[route]]
match = "GET localhost /echo/plain"
emit  = ['operation("plain")']
EOF2
cat > "$KLEIS_HOME/config/grants/app-test.toml" <<'EOF2'
name         = "app-test"
service      = "ghapp"
credential   = "github/test-app"
max_lifetime = "1h"

datalog = '''
check if operation($x);
allow if grant("app-test");
'''
EOF2
cat > "$KLEIS_HOME/config/credentials/github-test-app.toml" <<EOF2
name        = "github/test-app"
service     = "ghapp"
provider    = "github-app"
secret_file = "$WORK/app.pem"

[config]
app_id    = 1
owner     = "acme"
per_owner = true
api       = "https://localhost:$TLS_PORT"
EOF2
kill "$KLEISD_PID" 2>/dev/null; wait "$KLEISD_PID" 2>/dev/null
"$KLEISD" > "$WORK/kleisd-app.log" 2>&1 &
KLEISD_PID=$!
for _ in $(seq 50); do
  curl -s -o /dev/null "http://127.0.0.1:$TLS_KLEIS_PORT/" && break
  sleep 0.1
done
APP_TOKEN="$("$KLEIS" token issue --grant app-test --bearer ci@app --ttl 1h)"
check $? "issue a token for the App grant"
app() {
  curl -s --proxy "http://kleis:$APP_TOKEN@127.0.0.1:$TLS_KLEIS_PORT" --proxy-basic \
    --cacert "$CA" -w '\n%{http_code}' "https://localhost:$TLS_PORT$1" 2>&1
}
lookups() { curl -s --cacert "$WORK/origin.crt" "https://localhost:$TLS_PORT/lookups"; }

OUT="$(app /echo/repo/acme/x)"
echo "$OUT" | grep -q '"authorization": "Bearer inst-11"'
check $? "a request about acme goes out on acme's installation" "$OUT"
OUT="$(app /echo/repo/beta/y)"
echo "$OUT" | grep -q '"authorization": "Bearer inst-22"'
check $? "and one about beta on beta's" "$OUT"
OUT="$(app /echo/repo/ACME/z)"
echo "$OUT" | grep -q '"authorization": "Bearer inst-11"'
check $? "an owner is the same owner whatever its case" "$OUT"
OUT="$(app /echo/plain)"
echo "$OUT" | grep -q '"authorization": "Bearer inst-11"'
check $? "a request about no repository uses the configured owner" "$OUT"
OUT="$(app /echo/repo/nope/q)"
echo "$OUT" | grep -q '"authorization": "Bearer inst-11"'
check $? "an owner the App is not installed on falls back to the configured owner" "$OUT"
OUT="$(app /echo/repo/nope/r)"
echo "$OUT" | grep -q '"authorization": "Bearer inst-11"'
check $? "and does again, from what was remembered" "$OUT"
OUT="$(app /echo/repo/no.such/r)"
echo "$OUT" | grep -q '"authorization": "Bearer inst-11"'
check $? "a name that cannot be a GitHub account is never looked up" "$OUT"
OUT="$(lookups)"
echo "$OUT" | grep -q '"acme": 1' && echo "$OUT" | grep -q '"beta": 1' && echo "$OUT" | grep -q '"nope": 1'
! echo "$OUT" | grep -qF "no.such"
check $? "each owner was looked up once: the tokens and the miss are remembered" "$OUT"
echo "$OUT" | grep -q '"mint-11": 1'
check $? "and the owners without an installation share the configured owner's one token" "$OUT"
grep -q 'inst-11\|inst-22' "$KLEIS_HOME/data/audit.log"
if [ $? -eq 0 ]; then bad "no installation token reaches the audit log"; else ok "no installation token reaches the audit log"; fi
# Out of the way of the passthrough checks below, which pass `localhost` through.
rm -f "$KLEIS_HOME/config/services/ghapp.toml" "$KLEIS_HOME/config/grants/app-test.toml" \
  "$KLEIS_HOME/config/credentials/github-test-app.toml"

echo
echo "== issuers and passthrough"
cat > "$KLEIS_HOME/config/grants/maker.toml" <<'EOF2'
name         = "maker"
service      = "demo"
credential   = "demo/token"
max_lifetime = "1h"

datalog = '''
allowed("make") <- operation("make");
allowed("get") <- operation("get_thing"), thing($n), made($n);
check if allowed($x);
allow if grant("maker");
'''
EOF2
cat > "$KLEIS_HOME/config/config.toml" <<EOF2
listen = "127.0.0.1:$TLS_KLEIS_PORT"
mode = "connect"
upstream_ca_file = "$WORK/origin.crt"
passthrough = ["localhost"]
# The test origin is on the loopback and an arbitrary port, which passthrough
# refuses unless told otherwise.
passthrough_ports = [$ORIGIN_PORT]
passthrough_internal = true

[[issuer]]
name = "ci"
grants = ["echo-*"]
facts = ["job_*"]
max_ttl = "2h"
EOF2
kill "$KLEISD_PID" 2>/dev/null; wait "$KLEISD_PID" 2>/dev/null
"$KLEISD" > "$WORK/kleisd-issuer.log" 2>&1 &
KLEISD_PID=$!
for _ in $(seq 50); do
  curl -s -o /dev/null "http://127.0.0.1:$TLS_KLEIS_PORT/" && break
  sleep 0.1
done
ADMIN="http://127.0.0.1:$TLS_KLEIS_PORT/.kleis/v1"

ISSUER="$("$KLEIS" issuer token ci --ttl 1d)"
check $? "mint an issuer's credential"
OUT="$(curl -s -H "Authorization: Bearer $ISSUER" -H 'content-type: application/json' \
  -d '{"grants":["echo-only"],"bearer":"job-1","ttl":"1h","facts":[{"name":"job_id","terms":["1"]}]}' \
  "$ADMIN/tokens")"
JOB_TOKEN="$(echo "$OUT" | python3 -c 'import json,sys;print(json.load(sys.stdin)["token"])' 2>/dev/null)"
JOB_REV="$(echo "$OUT" | python3 -c 'import json,sys;print(json.load(sys.stdin)["revocation_ids"][0])' 2>/dev/null)"
[ -n "$JOB_TOKEN" ]; check $? "the issuer mints a token" "$OUT"
# Not `grep -q`: it stops reading at the first match, and kleis, still writing, fails on the
# closed pipe, which pipefail reports as a failure.
"$KLEIS" token inspect --token "$JOB_TOKEN" | grep 'issued_by("ci")' > /dev/null
check $? "which says who issued it" "$("$KLEIS" token inspect --token "$JOB_TOKEN")"
OUT="$(curl -s --proxy "http://kleis:$JOB_TOKEN@127.0.0.1:$TLS_KLEIS_PORT" \
  --proxy-basic --cacert "$CA" "https://127.0.0.1:$TLS_PORT/echo" 2>&1)"
echo "$OUT" | grep -q '"authorization": "Bearer upstream-secret-42"'
check $? "and the token spends its grant" "$OUT"

CODE="$(curl -s -o "$WORK/body" -w '%{http_code}' -H "Authorization: Bearer $ISSUER" \
  -H 'content-type: application/json' -d '{"grants":["dev-only"]}' "$ADMIN/tokens")"
[ "$CODE" = "403" ]; check $? "an issuer cannot name a grant outside its list" "got $CODE: $(cat "$WORK/body")"
CODE="$(curl -s -o "$WORK/body" -w '%{http_code}' -H "Authorization: Bearer $ISSUER" \
  -H 'content-type: application/json' \
  -d '{"grants":["echo-only"],"facts":[{"name":"operation","terms":["echo"]}]}' "$ADMIN/tokens")"
[ "$CODE" = "403" ]; check $? "nor state a fact the proxy gives meaning to" "got $CODE: $(cat "$WORK/body")"
CODE="$(curl -s -o "$WORK/body" -w '%{http_code}' -H "Authorization: Bearer $ISSUER" \
  -H 'content-type: application/json' -d '{"grants":["echo-only"],"ttl":"3h"}' "$ADMIN/tokens")"
[ "$CODE" = "403" ]; check $? "nor outlive its maximum" "got $CODE: $(cat "$WORK/body")"
CODE="$(curl -s -o "$WORK/body" -w '%{http_code}' -H "Authorization: Bearer $JOB_TOKEN" \
  -H 'content-type: application/json' -d '{"grants":["echo-only"]}' "$ADMIN/tokens")"
[ "$CODE" = "403" ]; check $? "and a bearer's token is not an issuer's" "got $CODE"

CODE="$(curl -s -o "$WORK/body" -w '%{http_code}' -H "Authorization: Bearer $ISSUER" \
  -H 'content-type: application/json' -d "{\"revocation_id\":\"$JOB_REV\"}" "$ADMIN/revoke")"
[ "$CODE" = "200" ]; check $? "the issuer revokes what it issued" "got $CODE: $(cat "$WORK/body")"
CODE="$(curl -s -o "$WORK/body" -w '%{http_code}' \
  --proxy "http://kleis:$JOB_TOKEN@127.0.0.1:$TLS_KLEIS_PORT" --proxy-basic --cacert "$CA" \
  "https://127.0.0.1:$TLS_PORT/echo")"
[ "$CODE" = "403" ] && grep -q revoked "$WORK/body"
check $? "and the token stops working at once" "got $CODE: $(cat "$WORK/body")"
CODE="$(curl -s -o "$WORK/body" -w '%{http_code}' -H "Authorization: Bearer $ISSUER" \
  -H 'content-type: application/json' \
  -d "{\"revocation_id\":\"$("$KLEIS" token inspect --token "$TLS_TOKEN" | sed -n '/revocation ids:/{n;p}' | tr -d ' ')\"}" \
  "$ADMIN/revoke")"
[ "$CODE" = "403" ]; check $? "but not what somebody else issued" "got $CODE: $(cat "$WORK/body")"

# A revocation made at the command line reaches the running daemon too.
ECHO_REV="$("$KLEIS" token inspect --token "$TLS_ECHO_TOKEN" | sed -n '/revocation ids:/{n;p}' | tr -d ' ')"
"$KLEIS" token revoke "$ECHO_REV" > /dev/null
sleep 4
CODE="$(curl -s -o "$WORK/body" -w '%{http_code}' \
  --proxy "http://kleis:$TLS_ECHO_TOKEN@127.0.0.1:$TLS_KLEIS_PORT" --proxy-basic --cacert "$CA" \
  "https://127.0.0.1:$TLS_PORT/echo")"
[ "$CODE" = "403" ] && grep -q revoked "$WORK/body"
check $? "a revocation at the command line reaches the running daemon" "got $CODE: $(cat "$WORK/body")"

PASS_TOKEN="$("$KLEIS" token issue --grant echo-only --bearer ci@pass --ttl 1h)"
# `localhost` is no manifest's, and the configuration lets it through: a blind
# tunnel, with nothing injected.
OUT="$(curl -s --proxytunnel --proxy "http://kleis:$PASS_TOKEN@127.0.0.1:$TLS_KLEIS_PORT" \
  --proxy-basic "http://localhost:$ORIGIN_PORT/echo" 2>&1)"
echo "$OUT" | grep -q '"path": "/echo"' && ! echo "$OUT" | grep -q 'upstream-secret-42'
check $? "a passthrough host is tunnelled without a credential" "$OUT"
OUT="$(curl -s --proxy "http://kleis:$PASS_TOKEN@127.0.0.1:$TLS_KLEIS_PORT" \
  --proxy-basic "http://localhost:$ORIGIN_PORT/echo" 2>&1)"
echo "$OUT" | grep -q '"path": "/echo"' && ! echo "$OUT" | grep -qi 'proxy-authorization'
check $? "and forwarded without the proxy's header" "$OUT"
CODE="$(curl -s -o /dev/null -w '%{http_code}' --proxytunnel \
  --proxy "http://kleis:$JOB_TOKEN@127.0.0.1:$TLS_KLEIS_PORT" --proxy-basic \
  "http://localhost:$ORIGIN_PORT/echo" 2>&1)"
[ "$CODE" != "200" ]; check $? "but not for a revoked token" "got $CODE"
CODE="$(curl -s -o /dev/null -w '%{http_code}' --proxytunnel \
  --proxy "http://kleis:$PASS_TOKEN@127.0.0.1:$TLS_KLEIS_PORT" --proxy-basic \
  "http://127.0.0.2:$ORIGIN_PORT/echo" 2>&1)"
[ "$CODE" != "200" ]; check $? "and not for a host the configuration does not name" "got $CODE"

echo
echo "== what a token made, it may use"
MAKER_TOKEN="$("$KLEIS" token issue --grant maker --bearer ci@maker --ttl 1h)"
MP="http://kleis:$MAKER_TOKEN@127.0.0.1:$TLS_KLEIS_PORT"
CODE="$(curl -s -o /dev/null -w '%{http_code}' --proxy "$MP" --proxy-basic --cacert "$CA" \
  "https://127.0.0.1:$TLS_PORT/echo/thing/widget")"
[ "$CODE" = "403" ]; check $? "a thing the token has not made is refused" "got $CODE"
CODE="$(curl -s -o /dev/null -w '%{http_code}' --proxy "$MP" --proxy-basic --cacert "$CA" \
  -X POST "https://127.0.0.1:$TLS_PORT/echo/make/widget")"
[ "$CODE" = "200" ]; check $? "making it succeeds" "got $CODE"
CODE="$(curl -s -o /dev/null -w '%{http_code}' --proxy "$MP" --proxy-basic --cacert "$CA" \
  "https://127.0.0.1:$TLS_PORT/echo/thing/widget")"
[ "$CODE" = "200" ]; check $? "and then the token that made it may use it" "got $CODE"
OTHER_MAKER="$("$KLEIS" token issue --grant maker --bearer ci@other --ttl 1h)"
CODE="$(curl -s -o /dev/null -w '%{http_code}' --proxy "http://kleis:$OTHER_MAKER@127.0.0.1:$TLS_KLEIS_PORT" \
  --proxy-basic --cacert "$CA" "https://127.0.0.1:$TLS_PORT/echo/thing/widget")"
[ "$CODE" = "403" ]; check $? "while another token may not" "got $CODE"

echo
echo "== connections that end badly leave no descriptors behind"
# Each way a connection can end other than cleanly, many times over: the client resetting
# it or going silent, a TLS handshake failing on either side, an origin that resets,
# closes early, stalls or is not there, a refusal, a request held for approval, a client
# that asks for a large answer and stops reading without leaving.  The
# daemon's open descriptors must come back to where they were after each kind; a client
# that reset its connection used to leave its socket open for good.
BAD_PORT="$(free_port)"
BAD_TLS_PORT="$(free_port)"
cat > "$KLEIS_HOME/config/config.toml" <<EOF2
listen = "127.0.0.1:$TLS_KLEIS_PORT"
mode = "connect"
upstream_ca_file = "$WORK/origin.crt"
passthrough = ["localhost"]
passthrough_ports = [$ORIGIN_PORT, $BAD_PORT]
passthrough_internal = true

[limits]
idle_timeout_seconds = 5
close_grace_seconds = 2
max_connections = 100
EOF2
kill "$KLEISD_PID" 2>/dev/null; wait "$KLEISD_PID" 2>/dev/null
"$KLEISD" > "$WORK/kleisd-descriptors.log" 2>&1 &
KLEISD_PID=$!
for _ in $(seq 50); do
  curl -s -o /dev/null "http://127.0.0.1:$TLS_KLEIS_PORT/" && break
  sleep 0.1
done
if [ -d "/proc/$KLEISD_PID/fd" ]; then
  python3 "$ROOT/scripts/descriptors.py" --pid "$KLEISD_PID" --proxy-port "$TLS_KLEIS_PORT" \
    --tls-port "$TLS_PORT" --plain-port "$ORIGIN_PORT" --bad-port "$BAD_PORT" \
    --bad-tls-port "$BAD_TLS_PORT" --origin-cert "$WORK/origin.crt" --origin-key "$WORK/origin.key" \
    --ca "$CA" --token "$PASS_TOKEN" --held-token "$HELD_TOKEN" --idle 5 --grace 2 > "$WORK/descriptors.out" 2>&1
  STATUS=$?
  cat "$WORK/descriptors.out"
  [ "$STATUS" = "0" ]; check $? "every kind of failed connection gives its descriptors back"
else
  ok "every kind of failed connection gives its descriptors back (skipped: no /proc)"
fi
grep -q 'open files allowed\|open files in use' "$WORK/kleisd-descriptors.log"
if [ $? -eq 0 ]; then bad "the daemon does not warn about its descriptor limit here" "$(cat "$WORK/kleisd-descriptors.log")"
else ok "the daemon does not warn about its descriptor limit here"; fi

echo
echo "== a daemon configured from files, as a NixOS module runs it"
DECL="$WORK/declared"
DECL_PORT="$(free_port)"
mkdir -p "$DECL/home/config/services" "$DECL/home/config/grants" "$DECL/home/config/credentials" "$DECL/secrets" "$DECL/issuers"
head -c 32 /dev/urandom | od -An -tx1 | tr -d ' \n' > "$DECL/secrets/root_key"
printf 'file-secret-77' > "$DECL/secrets/demo_token"
cp "$KLEIS_HOME/config/services/demo.toml" "$DECL/home/config/services/"
cp "$KLEIS_HOME/config/grants/echo.toml" "$DECL/home/config/grants/"
sed -i 's|credential   = "demo/token"|credential   = "demo/from-file"|' "$DECL/home/config/grants/echo.toml"
cat > "$DECL/home/config/credentials/demo.toml" <<EOF2
name        = "demo/from-file"
service     = "demo"
secret_file = "$DECL/secrets/demo_token"
EOF2
cat > "$DECL/home/config/config.toml" <<EOF2
listen = "127.0.0.1:$DECL_PORT"
mode = "rewrite"
passthrough = ["localhost"]

[[issuer]]
name = "ci"
grants = ["echo-*"]
facts = ["job_*"]
max_ttl = "2h"
token_file = "$DECL/issuers/ci.token"
EOF2
(
  export KLEIS_HOME="$DECL/home" KLEIS_ROOT_KEY_FILE="$DECL/secrets/root_key"
  unset KLEIS_STORE_KEY
  CHECK_OUT="$("$KLEISD" --check 2>&1)"
  echo "$CHECK_OUT" | grep -q "credential demo/from-file ← $DECL/secrets/demo_token$"
  check $? "the declared credential is found, and its file"
  "$KLEISD" > "$DECL/kleisd.log" 2>&1 &
  DECL_PID=$!
  for _ in $(seq 50); do
    curl -s -o /dev/null "http://127.0.0.1:$DECL_PORT/" && break
    sleep 0.1
  done
  [ -s "$DECL/issuers/ci.token" ]; check $? "the issuer's credential is written to its file"
  MODE="$(stat -c %a "$DECL/issuers/ci.token")"
  [ "$MODE" = "640" ]; check $? "readable by its group and nobody else" "mode $MODE"
  FIRST="$(cat "$DECL/issuers/ci.token")"
  OUT="$(curl -s -H "Authorization: Bearer $FIRST" -H 'content-type: application/json' \
    -d '{"grants":["echo-only"],"ttl":"1h"}' "http://127.0.0.1:$DECL_PORT/.kleis/v1/tokens")"
  JOB="$(echo "$OUT" | python3 -c 'import json,sys;print(json.load(sys.stdin)["token"])' 2>/dev/null)"
  [ -n "$JOB" ]; check $? "and it mints tokens" "$OUT"
  OUT="$(curl -s -H "Proxy-Authorization: Bearer $JOB" \
    "http://127.0.0.1:$DECL_PORT/http/127.0.0.1:$ORIGIN_PORT/echo")"
  echo "$OUT" | grep -q '"authorization": "Bearer file-secret-77"'
  check $? "a request spends the credential read from its file" "$OUT"
  printf 'file-secret-88' > "$DECL/secrets/demo_token"
  OUT="$(curl -s -H "Proxy-Authorization: Bearer $JOB" \
    "http://127.0.0.1:$DECL_PORT/http/127.0.0.1:$ORIGIN_PORT/echo")"
  echo "$OUT" | grep -q '"authorization": "Bearer file-secret-88"'
  check $? "and a rotated file is used without a restart" "$OUT"
  ! grep -rq 'file-secret' "$DECL/home/data" 2>/dev/null
  check $? "the secret is never copied into kleis's own files"
  # Passthrough is confined to public addresses and port 443 unless told otherwise.
  CODE="$(curl -s -o "$DECL/pt" -w '%{http_code}' --proxy "http://kleis:$JOB@127.0.0.1:$DECL_PORT" \
    --proxy-basic "http://localhost:443/")"
  [ "$CODE" != "200" ] && grep -q "does not tunnel to\|could not be reached" "$DECL/pt"
  check $? "passthrough does not reach the loopback by default" "got $CODE: $(cat "$DECL/pt")"
  CODE="$(curl -s -o "$DECL/pt" -w '%{http_code}' --proxy "http://kleis:$JOB@127.0.0.1:$DECL_PORT" \
    --proxy-basic "http://localhost:$ORIGIN_PORT/echo")"
  [ "$CODE" = "403" ]; check $? "nor a port it was not given" "got $CODE: $(cat "$DECL/pt")"
  # A request smuggled behind a body: the bytes after it are not relayed, and the
  # connection is closed rather than left with an answer nobody asked for.
  python3 - "$DECL_PORT" "$ORIGIN_PORT" "$JOB" > "$DECL/smuggle" <<'PY'
import socket, sys
port, origin, token = int(sys.argv[1]), sys.argv[2], sys.argv[3]
s = socket.create_connection(("127.0.0.1", port))
smuggled = f"GET /echo/SMUGGLED HTTP/1.1\r\nHost: 127.0.0.1:{origin}\r\n\r\n"
s.sendall((f"POST /http/127.0.0.1:{origin}/echo HTTP/1.1\r\nHost: 127.0.0.1\r\n"
           f"Proxy-Authorization: Bearer {token}\r\nContent-Length: 2\r\n\r\nhi" + smuggled).encode())
s.settimeout(5)
data = b""
try:
    while True:
        chunk = s.recv(65536)
        if not chunk: break
        data += chunk
except socket.timeout:
    pass
print(data.decode("latin1"))
PY
  [ "$(grep -c '^HTTP/1.1 ' "$DECL/smuggle")" = "1" ] && ! grep -q SMUGGLED "$DECL/smuggle"
  check $? "bytes behind a body are not relayed as a request" "$(head -c 400 "$DECL/smuggle")"
  # A chunked body goes on in kleis's own framing: no extension, no trailer, its own
  # size lines.  The origin reads chunked framing leniently, as some servers do.
  python3 - "$DECL_PORT" "$ORIGIN_PORT" "$JOB" > "$DECL/rechunk" <<'PY'
import socket, sys
port, origin, token = int(sys.argv[1]), sys.argv[2], sys.argv[3]
s = socket.create_connection(("127.0.0.1", port))
s.sendall((f"POST /http/127.0.0.1:{origin}/echo HTTP/1.1\r\nHost: 127.0.0.1\r\n"
           f"Proxy-Authorization: Bearer {token}\r\nTransfer-Encoding: chunked\r\n"
           "Connection: close\r\n\r\n"
           "5;ext=1\r\nhello\r\n3\r\nabc\r\n0\r\nx-a: 1\r\n\r\n").encode())
s.settimeout(5)
data = b""
try:
    while True:
        chunk = s.recv(65536)
        if not chunk: break
        data += chunk
except socket.timeout:
    pass
print(data.decode("latin1"))
PY
  grep -qF '"raw": "5\r\nhello\r\n3\r\nabc\r\n0\r\n\r\n"' "$DECL/rechunk"
  check $? "a chunked body reaches the origin framed by kleis, without extensions or trailers" \
    "$(head -c 600 "$DECL/rechunk")"
  # A request hidden behind a whitespace-only trailer line, which a lenient origin takes
  # for the end of the body: refused, and nothing reaches the origin.
  python3 - "$DECL_PORT" "$ORIGIN_PORT" "$JOB" > "$DECL/chunk-smuggle" <<'PY'
import socket, sys
port, origin, token = int(sys.argv[1]), sys.argv[2], sys.argv[3]
s = socket.create_connection(("127.0.0.1", port))
smuggled = f"GET /echo/SMUGGLED HTTP/1.1\r\nHost: 127.0.0.1:{origin}\r\n\r\n"
s.sendall((f"POST /http/127.0.0.1:{origin}/echo HTTP/1.1\r\nHost: 127.0.0.1\r\n"
           f"Proxy-Authorization: Bearer {token}\r\nTransfer-Encoding: chunked\r\n\r\n"
           "5\r\nhello\r\n0\r\n   \r\n" + smuggled + "\r\n").encode())
s.settimeout(5)
data = b""
try:
    while True:
        chunk = s.recv(65536)
        if not chunk: break
        data += chunk
except socket.timeout:
    pass
print(data.decode("latin1"))
PY
  head -1 "$DECL/chunk-smuggle" | grep -q '^HTTP/1.1 400' && ! grep -q SMUGGLED "$DECL/chunk-smuggle"
  check $? "a request hidden behind a whitespace-only trailer line is refused" \
    "$(head -c 400 "$DECL/chunk-smuggle")"
  # A Connection field naming Content-Length would have the head reach the origin with no
  # length while its bytes are still relayed: a body read as the next request, on a
  # connection pooled for the next bearer.  Refused; and the next bearer, on a pooled
  # connection, gets its own answer.
  python3 - "$DECL_PORT" "$ORIGIN_PORT" "$JOB" > "$DECL/conn-smuggle" <<'PY'
import socket, sys
port, origin, token = int(sys.argv[1]), sys.argv[2], sys.argv[3]
smug = f"GET /echo/SMUGGLED HTTP/1.1\r\nHost: 127.0.0.1:{origin}\r\n\r\n".encode()
s = socket.create_connection(("127.0.0.1", port))
s.sendall((f"GET /http/127.0.0.1:{origin}/echo?n=attacker HTTP/1.1\r\nHost: 127.0.0.1\r\n"
           f"Proxy-Authorization: Bearer {token}\r\nConnection: content-length\r\n"
           f"Content-Length: {len(smug)}\r\n\r\n").encode() + smug)
s.settimeout(5)
data = b""
try:
    while True:
        chunk = s.recv(65536)
        if not chunk: break
        data += chunk
except socket.timeout:
    pass
print(data.decode("latin1"))
PY
  head -1 "$DECL/conn-smuggle" | grep -q '^HTTP/1.1 400' && ! grep -q SMUGGLED "$DECL/conn-smuggle"
  check $? "a request whose Connection names Content-Length is refused" "$(head -c 400 "$DECL/conn-smuggle")"
  for n in 1 2 3; do
    OUT="$(curl -s -H "Proxy-Authorization: Bearer $JOB" \
      "http://127.0.0.1:$DECL_PORT/http/127.0.0.1:$ORIGIN_PORT/echo?n=victim$n")"
    echo "$OUT" | grep -q "\"path\": \"/echo?n=victim$n\"" && ! echo "$OUT" | grep -q SMUGGLED || break
  done
  echo "$OUT" | grep -q '"path": "/echo?n=victim3"'
  check $? "and the next requests, on the pooled connection, get their own answers" "$OUT"
  # The other direction: an origin whose Connection names its Content-Length.
  CODE="$(curl -s -o "$DECL/conn-resp" -w '%{http_code}' -H "Proxy-Authorization: Bearer $JOB" \
    "http://127.0.0.1:$DECL_PORT/http/127.0.0.1:$ORIGIN_PORT/echo?respond=connection-names-length")"
  [ "$CODE" = "502" ]; check $? "a response whose Connection names Content-Length is refused" \
    "got $CODE: $(cat "$DECL/conn-resp")"
  OUT="$(curl -s -H "Proxy-Authorization: Bearer $JOB" \
    "http://127.0.0.1:$DECL_PORT/http/127.0.0.1:$ORIGIN_PORT/echo?n=after")"
  echo "$OUT" | grep -q '"path": "/echo?n=after"'
  check $? "and the next request gets its own answer" "$OUT"
  # The next request — another connection, which may be given the pooled one to the
  # origin — gets its own answer, not one the smuggled request left there.
  OUT="$(curl -s -H "Proxy-Authorization: Bearer $JOB" \
    "http://127.0.0.1:$DECL_PORT/http/127.0.0.1:$ORIGIN_PORT/echo?n=second")"
  echo "$OUT" | grep -q '"path": "/echo?n=second"' && ! echo "$OUT" | grep -q SMUGGLED
  check $? "and the next request gets its own answer" "$OUT"
  CODE="$(curl -s -o /dev/null -w '%{http_code}' -H "Proxy-Authorization: Bearer $JOB" \
    "http://127.0.0.1:$DECL_PORT/http/127.0.0.1:$ORIGIN_PORT/echo%0d%0aX-Injected:%20yes")"
  [ "$CODE" = "400" ]; check $? "a CR LF in the path is refused" "got $CODE"
  CODE="$(curl -s --path-as-is -o /dev/null -w '%{http_code}' -H "Proxy-Authorization: Bearer $JOB" \
    "http://127.0.0.1:$DECL_PORT/http/127.0.0.1:$ORIGIN_PORT/echo/../x")"
  [ "$CODE" = "400" ]; check $? "and so is a dot segment" "got $CODE"
  kill "$DECL_PID" 2>/dev/null; wait "$DECL_PID" 2>/dev/null
  "$KLEISD" > "$DECL/kleisd2.log" 2>&1 &
  DECL_PID=$!
  for _ in $(seq 50); do
    curl -s -o /dev/null "http://127.0.0.1:$DECL_PORT/" && break
    sleep 0.1
  done
  [ "$(cat "$DECL/issuers/ci.token")" = "$FIRST" ]
  check $? "a restart keeps a credential that is still good"
  rm -rf "$DECL/home/data"
  kill "$DECL_PID" 2>/dev/null; wait "$DECL_PID" 2>/dev/null
  "$KLEISD" > "$DECL/kleisd3.log" 2>&1 &
  DECL_PID=$!
  for _ in $(seq 50); do
    curl -s -o /dev/null "http://127.0.0.1:$DECL_PORT/" && break
    sleep 0.1
  done
  CODE="$(curl -s -o /dev/null -w '%{http_code}' -H "Proxy-Authorization: Bearer $JOB" \
    "http://127.0.0.1:$DECL_PORT/http/127.0.0.1:$ORIGIN_PORT/echo")"
  [ "$CODE" = "200" ]; check $? "with the root key in a file, a token outlives the data directory" "got $CODE"
  kill "$DECL_PID" 2>/dev/null; wait "$DECL_PID" 2>/dev/null
  # The subshell's counts do not reach the parent; report through a file.
  echo "$PASS $FAIL" > "$DECL/counts"
)
read -r SUB_PASS SUB_FAIL < "$DECL/counts" 2>/dev/null || { SUB_PASS=0; SUB_FAIL=1; }
PASS=$SUB_PASS; FAIL=$SUB_FAIL
echo
echo "== an extension's service: the diff-reviewer platform, through its specs"
# The shipped extension, the orchestra example's specs and grant as they are, and two accounts,
# the agent token and the proposer token, bound to the TLS origin, which answers the agent API by
# echoing the request.  The platform's
# own spec is for GitHub, which the origin stands in for at 127.0.0.1: the GitHub extension,
# overridden in the configuration with api.github.com rewritten to that address.
DR="$WORK/diff-reviewer"
DR_PORT="$(free_port)"
mkdir -p "$DR/home/config/specs" "$DR/home/config/grants" "$DR/home/config/credentials" "$DR/secrets" "$DR/issuers"
head -c 32 /dev/urandom | od -An -tx1 | tr -d ' \n' > "$DR/secrets/root_key"
printf 'agent-secret-55' > "$DR/secrets/agent"
printf 'proposer-secret-77' > "$DR/secrets/proposer"
printf 'unused' > "$DR/secrets/github"
cp "$ROOT/examples/orchestra/specs/reviewer.kleis" "$ROOT/examples/orchestra/specs/diff-reviewer-poster.kleis" \
  "$ROOT/examples/orchestra/specs/rubric-proposer.kleis" \
  "$DR/home/config/specs/"
mkdir -p "$DR/home/config/extensions/github"
for f in extension.toml manifest.toml; do
  sed 's/api\.github\.com/127.0.0.1/g' "$ROOT/extensions/github/$f" > "$DR/home/config/extensions/github/$f"
done
printf 'pat-secret-66' > "$DR/secrets/pat"
cp "$ROOT/examples/orchestra/grants/orchestra-reviewer-github.toml" "$DR/home/config/grants/"
cat > "$DR/home/config/credentials/agent.toml" <<EOF2
name        = "diff-reviewer/agent"
service     = "diff-reviewer"
hosts       = ["localhost"]
secret_file = "$DR/secrets/agent"
EOF2
cat > "$DR/home/config/credentials/proposer.toml" <<EOF2
name        = "diff-reviewer/proposer"
service     = "diff-reviewer"
hosts       = ["localhost"]
secret_file = "$DR/secrets/proposer"
EOF2
cat > "$DR/home/config/credentials/chrisflav.toml" <<EOF2
name        = "github/chrisflav"
service     = "github"
secret_file = "$DR/secrets/pat"
EOF2
for c in orchestra-app orchestra-pat; do
  printf 'name = "github/%s"\nservice = "github"\nsecret_file = "%s"\n' "$c" "$DR/secrets/github" \
    > "$DR/home/config/credentials/$c.toml"
done
cat > "$DR/home/config/config.toml" <<EOF2
listen = "127.0.0.1:$DR_PORT"
mode = "connect"
upstream_ca_file = "$WORK/origin.crt"
extensions = ["github", "diff-reviewer"]

[limits]
max_decode_prefix = 2097152

[[issuer]]
name = "orchestra"
grants = ["orchestra-*"]
specs = ["reviewer", "rubric-proposer"]
facts = ["task_*"]
max_ttl = "24h"
token_file = "$DR/issuers/orchestra.token"
EOF2
(
  export KLEIS_HOME="$DR/home" KLEIS_ROOT_KEY_FILE="$DR/secrets/root_key" KLEIS_EXTENSIONS_DIR="$ROOT/extensions"
  unset KLEIS_STORE_KEY
  "$KLEISD" --check > "$DR/check.log" 2>&1
  check $? "the extension, both specs and the grant load" "$(tail -5 "$DR/check.log")"
  "$KLEISD" > "$DR/kleisd.log" 2>&1 &
  DECL_PID=$!
  for _ in $(seq 50); do
    curl -s -o /dev/null "http://127.0.0.1:$DR_PORT/" && break
    sleep 0.1
  done
  OUT="$(curl -s -H "Authorization: Bearer $(cat "$DR/issuers/orchestra.token")" \
    -H 'content-type: application/json' \
    -d '{"spec":"reviewer","ttl":"1h","bearer":"orchestra:t-1","facts":[
         {"name":"task_upstream","terms":["acme","widgets"]},{"name":"task_issue","terms":[7]}]}' \
    "http://127.0.0.1:$DR_PORT/.kleis/v1/derive")"
  TASK="$(echo "$OUT" | python3 -c 'import json,sys;print(json.load(sys.stdin)["token"])' 2>/dev/null)"
  [ -n "$TASK" ]; check $? "orchestra derives a reviewer token for one pull request" "$OUT"
  SETUP="$(curl -s -H "Authorization: Bearer $TASK" "http://127.0.0.1:$DR_PORT/.kleis/v1/setup")"
  echo "$SETUP" | python3 -c '
import json, sys
files = {f["path"]: f["content"] for f in json.load(sys.stdin)["files"]}
assert json.loads(files[".config/diff-reviewer/agent.json"]) == {"url": "https://localhost", "token": "kleis"}
' 2>/dev/null
  check $? "setup writes the agent's config, with the placeholder token" "$SETUP"
  agent() {
    curl -s --proxy "http://kleis:$TASK@127.0.0.1:$DR_PORT" --proxy-basic --cacert "$("$KLEIS" ca)" \
      -H "Authorization: Bearer kleis" -o "$DR/out" -w '%{http_code}' "$@"
  }
  API="https://localhost:$TLS_PORT/api/agent/v1/repos"
  CODE="$(agent "$API/acme/widgets/pulls/7")"
  [ "$CODE" = "200" ] && grep -q '"authorization": "Bearer agent-secret-55"' "$DR/out" \
    && ! grep -q 'Bearer kleis' "$DR/out" && ! grep -q 'proposer-secret-77' "$DR/out"
  check $? "the job of its own pull request is read on the agent token, the placeholder gone" "got $CODE: $(cat "$DR/out")"
  CODE="$(agent "$API/acme/widgets/pulls/7/diff")"
  [ "$CODE" = "200" ]; check $? "and its diff" "got $CODE: $(cat "$DR/out")"
  CODE="$(agent -H 'content-type: application/json' \
    -d '{"headSha":"abc","prType":null,"review":{"decision":"comment","body":"b","comments":[]}}' \
    "$API/acme/widgets/pulls/7/review")"
  [ "$CODE" = "200" ] && grep -q '"method": "POST"' "$DR/out" \
    && grep -q '"authorization": "Bearer agent-secret-55"' "$DR/out" && ! grep -q 'proposer-secret-77' "$DR/out"
  check $? "its review is submitted, on the agent token" "got $CODE: $(cat "$DR/out")"
  # The platform's largest, 200 comments, some 1.6 MB: past the default limits, inside the
  # example's.
  python3 -c '
import json
c = [{"file": f"F{i}.lean", "start_line": i, "end_line": i + 1, "category": "style",
      "severity": "minor", "body": "x" * 5400, "suggestion": "y" * 2600} for i in range(200)]
print(json.dumps({"headSha": "abc", "prType": None,
                  "review": {"decision": "comment", "body": "b", "comments": c}}))' > "$DR/big-submission"
  CODE="$(agent -H 'content-type: application/json' --data-binary @"$DR/big-submission" \
    "$API/acme/widgets/pulls/7/review")"
  [ "$CODE" = "200" ]; check $? "and a review of 200 comments" "got $CODE: $(head -c 300 "$DR/out")"
  CODE="$(agent "$API/acme/widgets/pulls/8")"
  [ "$CODE" = "403" ]; check $? "another pull request's job is refused" "got $CODE"
  CODE="$(agent "$API/acme/other/pulls/7")"
  [ "$CODE" = "403" ]; check $? "and another repository's" "got $CODE"
  CODE="$(agent "https://localhost:$TLS_PORT/api/v1/jobs")"
  [ "$CODE" = "403" ]; check $? "and the rest of the platform's API" "got $CODE"
  CODE="$(agent "$API/acme/widgets/proposals/0123456789abcdef")"
  [ "$CODE" = "403" ]; check $? "and a reviewer reaches no rubric proposal" "got $CODE"
  CODE="$(agent -H 'content-type: application/json' -d '{"rubric":"r"}' \
    "$API/acme/widgets/proposals/0123456789abcdef")"
  [ "$CODE" = "403" ] && ! grep -qE 'agent-secret-55|proposer-secret-77' "$DR/out"
  check $? "nor submits one, and no token goes out" "got $CODE: $(cat "$DR/out")"
  # A rubric proposal job: a repository, no pull request, and a spec of its own.
  OUT="$(curl -s -H "Authorization: Bearer $(cat "$DR/issuers/orchestra.token")" \
    -H 'content-type: application/json' \
    -d '{"spec":"rubric-proposer","ttl":"1h","bearer":"orchestra:t-2","facts":[
         {"name":"task_upstream","terms":["acme","widgets"]}]}' \
    "http://127.0.0.1:$DR_PORT/.kleis/v1/derive")"
  PROPOSER="$(echo "$OUT" | python3 -c 'import json,sys;print(json.load(sys.stdin)["token"])' 2>/dev/null)"
  [ -n "$PROPOSER" ]; check $? "orchestra derives a rubric-proposer token for one repository" "$OUT"
  proposer() {
    curl -s --proxy "http://kleis:$PROPOSER@127.0.0.1:$DR_PORT" --proxy-basic --cacert "$("$KLEIS" ca)" \
      -H "Authorization: Bearer kleis" -o "$DR/out" -w '%{http_code}' "$@"
  }
  CODE="$(proposer -H 'content-type: application/json' -d '{"rubric":"r"}' \
    "$API/acme/widgets/proposals/0123456789abcdef")"
  [ "$CODE" = "200" ] && grep -q '"authorization": "Bearer proposer-secret-77"' "$DR/out" \
    && ! grep -q 'agent-secret-55' "$DR/out" && ! grep -q 'Bearer kleis' "$DR/out"
  check $? "it submits its repository's proposal on the proposer token, never the agent's" "got $CODE: $(cat "$DR/out")"
  CODE="$(proposer "$API/acme/widgets/proposals/0123456789abcdef")"
  [ "$CODE" = "200" ] && grep -q '"authorization": "Bearer proposer-secret-77"' "$DR/out" \
    && ! grep -q 'agent-secret-55' "$DR/out"
  check $? "and reads its proposal job on the proposer token" "got $CODE: $(cat "$DR/out")"
  CODE="$(proposer "$API/acme/other/proposals/0123456789abcdef")"
  [ "$CODE" = "403" ]; check $? "but not another repository's" "got $CODE"
  CODE="$(proposer "$API/acme/widgets/pulls/7")"
  [ "$CODE" = "403" ] && ! grep -qE 'agent-secret-55|proposer-secret-77' "$DR/out"
  check $? "and reaches no review job" "got $CODE"
  CODE="$(proposer -H 'content-type: application/json' \
    -d '{"headSha":"abc","prType":null,"review":{"decision":"comment","body":"b","comments":[]}}' \
    "$API/acme/widgets/pulls/7/review")"
  [ "$CODE" = "403" ] && ! grep -qE 'agent-secret-55|proposer-secret-77' "$DR/out"
  check $? "nor submits a review, and no token goes out" "got $CODE: $(cat "$DR/out")"
  POSTER="$("$KLEIS" token issue --spec diff-reviewer-poster --bearer diff-reviewer --ttl 1h)"
  github() {
    curl -s --proxy "http://kleis:$POSTER@127.0.0.1:$DR_PORT" --proxy-basic --cacert "$("$KLEIS" ca)" \
      -H "Authorization: Bearer kleis" -o "$DR/out" -w '%{http_code}' "$@"
  }
  python3 -c '
import json
c = [{"path": f"F{i}.lean", "start_line": i, "line": i + 1, "side": "RIGHT", "start_side": "RIGHT",
      "body": "x" * 8000 + "\n```suggestion\nexact h\n```"} for i in range(200)]
print(json.dumps({"commit_id": "abc", "event": "COMMENT", "body": "b", "comments": c}))' > "$DR/big-review"
  CODE="$(github -H 'content-type: application/json' --data-binary @"$DR/big-review" \
    "https://127.0.0.1:$TLS_PORT/repos/chrisflav/kleis/pulls/7/reviews")"
  [ "$CODE" = "200" ] && grep -q '"authorization": "Bearer pat-secret-66"' "$DR/out" \
    && ! grep -q 'Bearer kleis' "$DR/out"
  check $? "the platform posts a review of 200 comments on a listed repository, with the PAT" \
    "got $CODE: $(head -c 300 "$DR/out")"
  CODE="$(github -H 'content-type: application/json' -d '{"event":"COMMENT","body":"b"}' \
    "https://127.0.0.1:$TLS_PORT/repos/acme/widgets/pulls/7/reviews")"
  [ "$CODE" = "403" ]; check $? "and none on a repository not listed" "got $CODE"
  kill "$DECL_PID" 2>/dev/null; wait "$DECL_PID" 2>/dev/null
  echo "$PASS $FAIL" > "$DR/counts"
)
read -r SUB_PASS SUB_FAIL < "$DR/counts" 2>/dev/null || { SUB_FAIL=$((FAIL+1)); SUB_PASS=$PASS; }
PASS=$SUB_PASS; FAIL=$SUB_FAIL
echo
echo "== the audit log"
"$KLEIS" audit verify | grep 'chain intact' > /dev/null
check $? "the audit chain is intact" "$("$KLEIS" audit verify)"
LINES="$(wc -l < "$KLEIS_HOME/data/audit.log")"
[ "$LINES" -ge 6 ]; check $? "every decision was recorded" "got $LINES lines"
grep -q 'upstream-secret-42' "$KLEIS_HOME/data/audit.log"
if [ $? -eq 0 ]; then bad "the log never contains the secret"; else ok "the log never contains the secret"; fi

echo
if [ "$FAIL" -eq 0 ]; then
  echo "$PASS checks passed"
  exit 0
else
  echo "$PASS passed, $FAIL FAILED"
  echo "--- kleisd log ---"; tail -30 "$WORK/kleisd.log"
  exit 1
fi
