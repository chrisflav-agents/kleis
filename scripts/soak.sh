#!/usr/bin/env bash
# A soak test: run kleisd against local origins under a mixed load for a while and
# record its memory, threads and descriptors over time.
#
#   scripts/soak.sh [ROUNDS] [CSV]
#
# Everything happens in a temporary KLEIS_HOME, as in `scripts/integration.sh`: a TLS
# origin the proxy intercepts CONNECT tunnels to, a plain one it passes through, a git
# repository pushed to over https, an issuer minting and revoking tokens, and a grant
# whose requests are held for approval.  The load itself is `scripts/soak.py`, which
# prints a summary and writes one sample per second to CSV (default: soak.csv in the
# temporary directory, printed at the end).
#
# What to look at: `rss` after the load has stopped and the daemon has been idle for a
# while (`settled`) against the same after the warm-up (`warm`).  A daemon that keeps
# nothing per request settles near where it warmed up whatever the number of rounds;
# one that leaks grows with them.  `threads` and `fds` settled should be back near their
# warm values too: a connection that never finished holds one of each.
set -uo pipefail

enter() { cd "$1" || { printf 'kleis-soak: cannot enter %s\n' "$1" >&2; exit 1; }; }

# Nothing from the invoking environment steers the clients elsewhere: every request
# goes to the daemon under test, and git trusts its CA alone.
unset HTTP_PROXY HTTPS_PROXY http_proxy https_proxy ALL_PROXY all_proxy NO_PROXY no_proxy GIT_SSL_CAINFO \
  GIT_CONFIG_COUNT GIT_CONFIG_KEY_0 GIT_CONFIG_VALUE_0 SSL_CERT_FILE CURL_CA_BUNDLE

ROUNDS="${1:-200}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WORK="$(mktemp -d)"
CSV="${2:-$WORK/soak.csv}"
export KLEIS_HOME="$WORK/home"
export KLEIS_STORE_KEY="$(printf '%064d' 7)"
# `KLEIS_BIN` runs another build, to compare a change against what it changed.
BIN="${KLEIS_BIN:-$ROOT/.lake/build/bin}"
KLEIS="$BIN/kleis"
KLEISD="$BIN/kleisd"

cleanup() {
  [ -n "${KLEISD_PID:-}" ] && kill "$KLEISD_PID" 2>/dev/null
  [ -n "${ORIGIN_PID:-}" ] && kill "$ORIGIN_PID" 2>/dev/null
  [ -n "${TLS_ORIGIN_PID:-}" ] && kill "$TLS_ORIGIN_PID" 2>/dev/null
  [ -n "${KEEP_WORK:-}" ] && echo "work kept in $WORK" || rm -rf "$WORK/home" "$WORK/repos" "$WORK/clone"
}
trap cleanup EXIT

free_port() { python3 -c 'import socket;s=socket.socket();s.bind(("127.0.0.1",0));print(s.getsockname()[1]);s.close()'; }

ORIGIN_PORT="$(free_port)"
TLS_PORT="$(free_port)"
KLEIS_PORT="$(free_port)"

mkdir -p "$KLEIS_HOME/config/services" "$KLEIS_HOME/config/grants" "$WORK/repos"

openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:P-256 -nodes -days 1 \
  -keyout "$WORK/origin.key" -out "$WORK/origin.crt" \
  -subj "/CN=127.0.0.1" -addext "subjectAltName=IP:127.0.0.1,DNS:localhost" >/dev/null 2>&1 \
  || { echo "kleis-soak: openssl could not mint the origin's certificate" >&2; exit 1; }

git init --quiet --bare "$WORK/repos/soak.git"
git -C "$WORK/repos/soak.git" config http.receivepack true
python3 "$ROOT/scripts/origin.py" "$ORIGIN_PORT" "$WORK/repos" &
ORIGIN_PID=$!
python3 "$ROOT/scripts/origin.py" "$TLS_PORT" "$WORK/repos" "$WORK/origin.crt" "$WORK/origin.key" &
TLS_ORIGIN_PID=$!

cat > "$KLEIS_HOME/config/config.toml" <<EOF
listen = "127.0.0.1:$KLEIS_PORT"
mode = "connect"
upstream_ca_file = "$WORK/origin.crt"
passthrough = ["localhost"]
passthrough_ports = [$ORIGIN_PORT]
passthrough_internal = true

[limits]
# Short, so that the idle period after the load shows whether silent connections are
# reaped: the settle phase is longer than this.
idle_timeout_seconds = ${SOAK_IDLE_TIMEOUT:-30}

[approvals]
max_pending = 100000

[[issuer]]
name = "soak"
grants = ["echo-*"]
max_ttl = "2h"
EOF

cat > "$KLEIS_HOME/config/services/demo.toml" <<'EOF'
name  = "demo"
hosts = ["127.0.0.1"]

datalog = '''
ref_update($ref) <-
  body($p, $ref), $p.length() == 3, $p.get(0) == "updates", $p.get(2) == "ref";
'''

[credential]
provider = "static"
hosts    = ["127.0.0.1"]
strip    = ["cookie"]

[[credential.inject]]
kind     = "header"
name     = "Authorization"
template = "Bearer {{secret}}"

[[decoder]]
media   = ["application/x-git-receive-pack-request"]
decoder = "git-receive-pack"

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
EOF

cat > "$KLEIS_HOME/config/grants/git.toml" <<'EOF'
name         = "git"
service      = "demo"
credential   = "demo/token"
max_lifetime = "24h"

datalog = '''
allowed_operation("push") <- operation("push");
allowed_operation("fetch") <- operation("fetch");
allowed_operation("discover") <- operation("discover");
check if allowed_operation($x);
reject if ref_update($ref), !$ref.starts_with("refs/heads/soak/");
allow if grant("git");
'''
EOF

cat > "$KLEIS_HOME/config/grants/echo.toml" <<'EOF'
name         = "echo-only"
service      = "demo"
credential   = "demo/token"
max_lifetime = "24h"

datalog = '''
check if operation("echo");
allow if grant("echo-only");
'''
EOF

cat > "$KLEIS_HOME/config/grants/held.toml" <<'EOF'
name         = "echo-held"
service      = "demo"
credential   = "demo/token"
max_lifetime = "24h"

datalog = '''
check if operation("echo");
approve if grant("echo-held");
'''
EOF

printf 'upstream-secret-42' | "$KLEIS" credential add demo/token --service demo --secret - >/dev/null \
  || { echo "kleis-soak: could not add the credential" >&2; exit 1; }
ECHO_TOKEN="$("$KLEIS" token issue --grant echo-only --bearer soak@echo --ttl 24h)"
HELD_TOKEN="$("$KLEIS" token issue --grant echo-held --bearer soak@held --ttl 24h)"
GIT_TOKEN="$("$KLEIS" token issue --grant git --bearer soak@git --ttl 24h)"
ISSUER="$("$KLEIS" issuer token soak --ttl 1d)"

"$KLEISD" > "$WORK/kleisd.log" 2>&1 &
KLEISD_PID=$!
for _ in $(seq 100); do
  curl -s -o /dev/null "http://127.0.0.1:$KLEIS_PORT/" && break
  sleep 0.1
done
CA="$("$KLEIS" ca)"

# git, through the proxy, into a clone of its own; global configuration is left alone.
export GIT_CONFIG_GLOBAL="$WORK/gitconfig"
git config --global http.proxy "http://kleis:$GIT_TOKEN@127.0.0.1:$KLEIS_PORT"
git config --global http.proxyAuthMethod basic
# One request with a length rather than a `0000` probe followed by a chunked body: the
# probe has no ref updates, which the grant here refuses as undecodable.
git config --global http.postBuffer 268435456
git config --global http.sslCAInfo "$CA"
git config --global user.email soak@example.org
git config --global user.name soak
git config --global init.defaultBranch main
mkdir -p "$WORK/clone"; enter "$WORK/clone"
git init --quiet
git remote add origin "https://127.0.0.1:$TLS_PORT/soak.git"
enter "$ROOT"

python3 "$ROOT/scripts/soak.py" \
  --pid "$KLEISD_PID" --proxy-port "$KLEIS_PORT" --tls-port "$TLS_PORT" \
  --plain-port "$ORIGIN_PORT" --ca "$CA" --echo-token "$ECHO_TOKEN" \
  --held-token "$HELD_TOKEN" --issuer "$ISSUER" --clone "$WORK/clone" \
  --rounds "$ROUNDS" --csv "$CSV"
STATUS=$?
echo "samples in $CSV; daemon log in $WORK/kleisd.log"
exit $STATUS
