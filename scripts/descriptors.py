#!/usr/bin/env python3
"""Connections that end badly must not leave descriptors behind in kleisd.

Drives a running daemon through each way a connection can end other than cleanly -- the
client resetting it, closing mid-request or going silent, a TLS handshake that fails on
either side, an origin that resets, closes early, stalls or cannot be reached, a refusal,
a request held for approval, a client that asks for a large answer and stops reading --
many times over, and checks after each kind that the daemon's open descriptors
(/proc/PID/fd) are back where they were before.

It runs its own misbehaving origin, plain and over TLS, on the ports it is given: the
request path says what it does (`/echo?misbehave=reset`, `close`, `stall`).

Prints one line per kind and exits non-zero if any kind left descriptors behind.
"""
import argparse, base64, os, socket, ssl, struct, sys, threading, time

ap = argparse.ArgumentParser()
ap.add_argument("--pid", type=int, required=True)
ap.add_argument("--proxy-port", type=int, required=True)
ap.add_argument("--tls-port", type=int, required=True, help="the well-behaved TLS origin")
ap.add_argument("--plain-port", type=int, required=True, help="the well-behaved plain origin")
ap.add_argument("--bad-port", type=int, required=True)
ap.add_argument("--bad-tls-port", type=int, required=True)
ap.add_argument("--origin-cert", required=True)
ap.add_argument("--origin-key", required=True)
ap.add_argument("--ca", required=True, help="kleis's CA, for intercepted tunnels")
ap.add_argument("--token", required=True)
ap.add_argument("--held-token", required=True)
ap.add_argument("--rounds", type=int, default=30)
ap.add_argument("--idle", type=float, default=5, help="the daemon's idle timeout, seconds")
ap.add_argument("--grace", type=float, default=5,
                help="the daemon's close grace (limits.close_grace_seconds), seconds")
ap.add_argument("--slack", type=int, default=4,
                help="descriptors a kind may leave open: idle origin connections kept for reuse")
args = ap.parse_args()


def fds():
    return len(os.listdir(f"/proc/{args.pid}/fd"))


# ---------------------------------------------------------------- a misbehaving origin

def misbehave(conn):
    conn.settimeout(30)
    try:
        head = b""
        while b"\r\n\r\n" not in head:
            chunk = conn.recv(4096)
            if not chunk:
                return
            head += chunk
        line = head.split(b"\r\n", 1)[0].decode("latin1")
        if "misbehave=reset" in line:
            rst(conn)
            return
        if "misbehave=close" in line:
            pass
        elif "misbehave=stall" in line:
            time.sleep(2)
        elif "misbehave=half" in line:
            conn.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 100000\r\n\r\n" + b"x" * 1000)
            rst(conn)
            return
        else:
            conn.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok")
        conn.close()
    except Exception:
        try:
            conn.close()
        except Exception:
            pass


def serve(port, tls):
    ctx = None
    if tls:
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        ctx.load_cert_chain(args.origin_cert, args.origin_key)
    srv = socket.socket()
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.bind(("127.0.0.1", port))
    srv.listen(128)

    def loop():
        while True:
            conn, _ = srv.accept()

            def one(conn=conn):
                if ctx is not None:
                    try:
                        conn = ctx.wrap_socket(conn, server_side=True)
                    except Exception:
                        conn.close()
                        return
                misbehave(conn)
            threading.Thread(target=one, daemon=True).start()
    threading.Thread(target=loop, daemon=True).start()


serve(args.bad_port, False)
serve(args.bad_tls_port, True)


# ---------------------------------------------------------------- clients

def auth(token):
    return "Proxy-Authorization: Basic " + base64.b64encode(f"kleis:{token}".encode()).decode()


def conn():
    s = socket.create_connection(("127.0.0.1", args.proxy_port))
    s.settimeout(15)
    return s


def rst(s):
    """Close with a reset rather than a FIN, as a killed client's kernel does."""
    s.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
    s.close()


def drain(s):
    try:
        while s.recv(65536):
            pass
    except Exception:
        pass


def connect(host, port, token=None):
    s = conn()
    s.sendall(f"CONNECT {host}:{port} HTTP/1.1\r\nHost: {host}:{port}\r\n"
              f"{auth(token or args.token)}\r\n\r\n".encode())
    head = b""
    while b"\r\n\r\n" not in head:
        c = s.recv(1)
        if not c:
            break
        head += c
    return s


def intercepted(port, token=None):
    s = connect("127.0.0.1", port, token)
    return ssl.create_default_context(cafile=args.ca).wrap_socket(s, server_hostname="127.0.0.1")


def get(path, host="127.0.0.1"):
    return f"GET {path} HTTP/1.1\r\nHost: {host}\r\n\r\n".encode()


def client_resets_mid_head():
    s = conn(); s.sendall(b"GET /x HTTP/1.1\r\nHo"); rst(s)

def client_closes_mid_head():
    s = conn(); s.sendall(b"GET /x HTTP/1.1\r\nHo"); s.close()

def client_connects_and_leaves():
    conn().close()

def refused_without_token():
    s = conn(); s.sendall(get("http://127.0.0.1/")); drain(s); s.close()

def refused_without_token_then_reset():
    s = conn(); s.sendall(get("http://127.0.0.1/")); s.recv(10); rst(s)

def client_tls_garbage():
    s = connect("127.0.0.1", args.tls_port)
    s.sendall(b"\x16\x03\x01\x00\x05hello" + b"x" * 100); drain(s); s.close()

def client_rejects_certificate():
    s = connect("127.0.0.1", args.tls_port)
    try:
        ssl.create_default_context().wrap_socket(s, server_hostname="127.0.0.1")
    except Exception:
        pass
    s.close()

def client_resets_after_connect():
    rst(connect("127.0.0.1", args.tls_port))

def intercepted_ok():
    t = intercepted(args.tls_port); t.sendall(get("/echo")); t.recv(65536); t.close()

def intercepted_client_resets_mid_response():
    t = intercepted(args.tls_port); t.sendall(get("/echo?size=4000000")); t.recv(10); rst(t)

def intercepted_refused_403():
    t = intercepted(args.tls_port); t.sendall(get("/not-a-route")); drain(t); t.close()

def intercepted_origin_unreachable_502():
    s = socket.socket(); s.bind(("127.0.0.1", 0)); dead = s.getsockname()[1]; s.close()
    t = intercepted(dead); t.sendall(get("/echo")); drain(t); t.close()

def intercepted_origin_not_tls():
    t = intercepted(args.bad_port); t.sendall(get("/echo")); drain(t); t.close()

def intercepted_origin_resets():
    t = intercepted(args.bad_tls_port); t.sendall(get("/echo?misbehave=reset")); drain(t); t.close()

def intercepted_origin_closes_early():
    t = intercepted(args.bad_tls_port); t.sendall(get("/echo?misbehave=close")); drain(t); t.close()

def intercepted_origin_resets_mid_body():
    t = intercepted(args.bad_tls_port); t.sendall(get("/echo?misbehave=half")); drain(t); t.close()

def intercepted_client_leaves_while_origin_stalls():
    t = intercepted(args.bad_tls_port); t.sendall(get("/echo?misbehave=stall")); rst(t)

def held_for_approval_then_reset():
    t = intercepted(args.tls_port, args.held_token); t.sendall(get("/echo")); t.recv(10); rst(t)

def passthrough_ok():
    s = connect("localhost", args.plain_port); s.sendall(get("/echo", "localhost")); s.recv(65536); s.close()

def passthrough_client_resets():
    s = connect("localhost", args.plain_port); s.sendall(get("/echo?size=4000000", "localhost")); rst(s)

def passthrough_client_leaves():
    connect("localhost", args.plain_port).close()

def passthrough_origin_resets():
    s = connect("localhost", args.bad_port); s.sendall(get("/echo?misbehave=reset", "localhost")); drain(s); s.close()

def passthrough_port_refused():
    s = connect("localhost", 1); drain(s); s.close()

def forwarded_origin_resets():
    s = conn()
    s.sendall(f"GET http://localhost:{args.bad_port}/echo?misbehave=reset HTTP/1.1\r\n"
              f"Host: localhost:{args.bad_port}\r\n{auth(args.token)}\r\n\r\n".encode())
    drain(s); s.close()

def forwarded_client_resets():
    s = conn()
    s.sendall(f"GET http://localhost:{args.plain_port}/echo?size=4000000 HTTP/1.1\r\n"
              f"Host: localhost:{args.plain_port}\r\n{auth(args.token)}\r\n\r\n".encode())
    s.recv(10); rst(s)


KINDS = [v for k, v in list(globals().items())
         if callable(v) and getattr(v, "__module__", None) == "__main__"
         and k not in ("fds", "misbehave", "serve", "auth", "conn", "rst", "drain", "connect",
                       "intercepted", "get", "settle", "silent_clients")]


def settle(target, seconds):
    """Wait for the count to come down to `target`, for at most `seconds`."""
    deadline = time.time() + seconds
    while time.time() < deadline:
        n = fds()
        if n <= target:
            return n
        time.sleep(0.2)
    return fds()


# One of each first, so that whatever is opened once and kept -- a pooled origin
# connection, the audit log -- is in the baseline rather than counted as a leak.
for fn in KINDS:
    try:
        fn()
    except Exception:
        pass
time.sleep(1)
baseline = fds()
print(f"  baseline: {baseline} open descriptors")
failed = 0
for fn in KINDS:
    # Measured from where the kind before left the count, so that a leak is put down to
    # the kind that caused it rather than to every one after it.
    start = max(baseline, settle(baseline, 10))
    errors = 0
    for _ in range(args.rounds):
        try:
            fn()
        except Exception:
            errors += 1
    after = settle(start + args.slack, 10)
    leaked = after > start + args.slack
    failed += leaked
    print(f"  {'FAIL' if leaked else 'ok  '} {fn.__name__.replace('_', ' ')}: "
          f"{start} open before {args.rounds} rounds, {after} after"
          f"{f' ({errors} raised client-side)' if errors else ''}", flush=True)

# Clients that connect and say nothing are ended by the idle timeout.
start = max(baseline, settle(baseline, 10))
silent = [conn() for _ in range(args.rounds)]
for s in silent[: len(silent) // 2]:
    s.sendall(b"GET /x HTTP/1.1\r\n")
after = settle(start + args.slack, args.idle + 35)
leaked = after > start + args.slack
failed += leaked
print(f"  {'FAIL' if leaked else 'ok  '} silent clients are reaped: {after} open", flush=True)
for s in silent:
    s.close()

# Clients that ask for more than the sockets buffer and then neither read nor leave: the
# daemon's write to them stalls, and a close that waited for it to drain would keep the
# descriptors, the client's and the origin's, for as long as the client stays.
BIG = 64 * 1024 * 1024


def small_conn():
    """A connection to the proxy whose receive buffer is as small as the kernel allows."""
    s = socket.socket()
    s.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
    s.connect(("127.0.0.1", args.proxy_port))
    s.settimeout(15)
    return s


def stops_reading_intercepted():
    s = small_conn()
    s.sendall(f"CONNECT 127.0.0.1:{args.tls_port} HTTP/1.1\r\nHost: 127.0.0.1:{args.tls_port}\r\n"
              f"{auth(args.token)}\r\n\r\n".encode())
    head = b""
    while b"\r\n\r\n" not in head:
        c = s.recv(1)
        if not c:
            break
        head += c
    t = ssl.create_default_context(cafile=args.ca).wrap_socket(s, server_hostname="127.0.0.1")
    t.sendall(get(f"/echo?size={BIG}"))
    t.recv(10)
    return t


def stops_reading_passthrough():
    s = small_conn()
    s.sendall(f"CONNECT localhost:{args.plain_port} HTTP/1.1\r\nHost: localhost:{args.plain_port}\r\n"
              f"{auth(args.token)}\r\n\r\n".encode())
    s.sendall(get(f"/echo?size={BIG}", "localhost"))
    s.recv(10)
    return s


def stops_reading_forwarded():
    s = small_conn()
    s.sendall(f"GET http://localhost:{args.plain_port}/echo?size={BIG} HTTP/1.1\r\n"
              f"Host: localhost:{args.plain_port}\r\n{auth(args.token)}\r\n\r\n".encode())
    s.recv(10)
    return s


for fn in (stops_reading_intercepted, stops_reading_passthrough, stops_reading_forwarded):
    start = max(baseline, settle(baseline, 10))
    held, errors = [], 0
    for _ in range(10):
        try:
            held.append(fn())
        except Exception:
            errors += 1
    # The idle timeout ends each of them, its write still pending; the descriptors must come
    # back while the clients are still connected.
    after = settle(start + args.slack, args.idle + args.grace + 30)
    leaked = after > start + args.slack
    failed += leaked
    print(f"  {'FAIL' if leaked else 'ok  '} {fn.__name__.replace('_', ' ')}, still connected: "
          f"{start} open before {len(held)} clients, {after} after"
          f"{f' ({errors} raised client-side)' if errors else ''}", flush=True)
    for s in held:
        try:
            s.close()
        except Exception:
            pass

sys.exit(1 if failed else 0)
