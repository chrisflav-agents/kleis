#!/usr/bin/env python3
"""The load behind `scripts/soak.sh`, and the sampler watching kleisd under it.

Each round runs a mix of what a busy kleisd serves, in parallel:

- intercepted https requests through CONNECT, several on one tunnel (keep-alive);
- large downloads and large uploads through CONNECT;
- a git push of a fresh commit with a large blob, over https through the proxy;
- blind passthrough tunnels;
- tokens minted and revoked through the issuer API, so the revocation list grows and
  the daemon reloads it;
- requests held for approval, polled and withdrawn;
- CONNECT tunnels a client opens and then leaves silent, and requests whose body
  never arrives -- what a killed agent leaves behind.

A sampler reads /proc/<pid> once a second: resident memory, its high-water mark, threads
and open descriptors.  After the load stops the daemon is left idle for `--settle`
seconds, and the summary compares where it settled with where it was after warming up.
"""
import argparse, base64, csv, json, os, random, socket, ssl, subprocess, sys, threading, time
import urllib.request
from concurrent.futures import ThreadPoolExecutor

p = argparse.ArgumentParser()
p.add_argument("--pid", type=int, required=True)
p.add_argument("--proxy-port", type=int, required=True)
p.add_argument("--tls-port", type=int, required=True)
p.add_argument("--plain-port", type=int, required=True)
p.add_argument("--ca", required=True)
p.add_argument("--echo-token", required=True)
p.add_argument("--held-token", required=True)
p.add_argument("--issuer", required=True)
p.add_argument("--clone", required=True)
p.add_argument("--rounds", type=int, default=200)
p.add_argument("--workers", type=int, default=16)
p.add_argument("--big", type=int, default=8 * 1024 * 1024, help="bytes per large transfer")
p.add_argument("--stalled", type=int, default=4, help="silent connections left per round")
p.add_argument("--settle", type=int, default=45)
p.add_argument("--csv", required=True)
args = p.parse_args()

PROXY = ("127.0.0.1", args.proxy_port)
ADMIN = f"http://127.0.0.1:{args.proxy_port}/.kleis/v1"
errors = {}
errors_lock = threading.Lock()


def proc_sample():
    status = {}
    try:
        with open(f"/proc/{args.pid}/status") as f:
            for line in f:
                k, _, v = line.partition(":")
                status[k] = v.strip()
        fds = len(os.listdir(f"/proc/{args.pid}/fd"))
    except FileNotFoundError:
        return None
    kb = lambda k: int(status.get(k, "0 kB").split()[0])
    return {"rss_kb": kb("VmRSS"), "hwm_kb": kb("VmHWM"),
            "threads": int(status.get("Threads", "0")), "fds": fds}


samples = []
phase = ["warmup"]
stop_sampling = threading.Event()


def sampler():
    start = time.time()
    while not stop_sampling.is_set():
        s = proc_sample()
        if s is None:
            print("kleis-soak: kleisd is gone", file=sys.stderr)
            os._exit(1)
        s["t"] = round(time.time() - start, 1)
        s["phase"] = phase[0]
        samples.append(s)
        time.sleep(1)


def note(kind, e):
    with errors_lock:
        errors.setdefault(kind, [0, ""])
        errors[kind][0] += 1
        errors[kind][1] = str(e)[:200]


def basic(token):
    return "Basic " + base64.b64encode(f"kleis:{token}".encode()).decode()


def connect_tunnel(host, port, token):
    s = socket.create_connection(PROXY, timeout=60)
    s.sendall(f"CONNECT {host}:{port} HTTP/1.1\r\nHost: {host}:{port}\r\n"
              f"Proxy-Authorization: {basic(token)}\r\n\r\n".encode())
    head = b""
    while b"\r\n\r\n" not in head:
        chunk = s.recv(4096)
        if not chunk:
            raise IOError("proxy closed during CONNECT")
        head += chunk
    if b" 200 " not in head.split(b"\r\n")[0]:
        raise IOError(head.split(b"\r\n")[0].decode())
    return s


TLS = ssl.create_default_context(cafile=args.ca)


def read_response(f):
    status = f.readline()
    if not status:
        raise IOError("no response")
    length, chunked = None, False
    while True:
        line = f.readline()
        if line in (b"\r\n", b"\n", b""):
            break
        k, _, v = line.decode().partition(":")
        if k.lower() == "content-length":
            length = int(v)
        if k.lower() == "transfer-encoding" and "chunked" in v.lower():
            chunked = True
    n = 0
    if length is not None:
        while n < length:
            got = f.read(min(65536, length - n))
            if not got:
                raise IOError("short body")
            n += len(got)
    elif chunked:
        while True:
            size = int(f.readline().split(b";")[0], 16)
            if size == 0:
                f.readline()
                break
            f.read(size)
            f.readline()
            n += size
    return int(status.split()[1]), n


def intercepted(requests):
    """Several requests on one intercepted tunnel: small ones, and maybe a big one."""
    s = connect_tunnel("127.0.0.1", args.tls_port, args.echo_token)
    t = TLS.wrap_socket(s, server_hostname="127.0.0.1")
    f = t.makefile("rb")
    try:
        for method, path, body in requests:
            head = (f"{method} {path} HTTP/1.1\r\nHost: 127.0.0.1:{args.tls_port}\r\n"
                    f"Content-Length: {len(body)}\r\n\r\n").encode()
            t.sendall(head)
            if body:
                view = memoryview(body)
                for i in range(0, len(body), 1 << 20):
                    t.sendall(view[i:i + (1 << 20)])
            status, _ = read_response(f)
            if status != 200:
                raise IOError(f"{method} {path}: {status}")
    finally:
        t.close()


def small_requests():
    intercepted([("GET", "/echo", b"")] * random.randint(1, 8))


def big_download():
    intercepted([("GET", f"/echo?size={args.big}", b""), ("GET", "/echo", b"")])


def big_upload():
    intercepted([("POST", "/echo?respond=length", os.urandom(args.big))])


push_lock = threading.Lock()
push_count = [0]


def git_push():
    with push_lock:
        push_count[0] += 1
        n = push_count[0]
        with open(os.path.join(args.clone, f"blob-{n % 4}"), "wb") as f:
            f.write(os.urandom(args.big // 2))
        run = lambda *a: subprocess.run(["git", "-C", args.clone, *a], check=True,
                                        stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        run("add", "-A")
        run("commit", "--quiet", "-m", f"soak {n}")
        run("push", "--quiet", "--force", "origin", f"HEAD:refs/heads/soak/{n % 8}")


def passthrough():
    s = connect_tunnel("localhost", args.plain_port, args.echo_token)
    try:
        s.sendall(f"GET /echo HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n".encode())
        status, _ = read_response(s.makefile("rb"))
        if status != 200:
            raise IOError(f"passthrough: {status}")
    finally:
        s.close()


def admin(path, token, body):
    req = urllib.request.Request(f"{ADMIN}/{path}", data=json.dumps(body).encode(),
                                 headers={"Authorization": f"Bearer {token}",
                                          "Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as r:
        return json.load(r)


def issue_and_revoke():
    out = admin("tokens", args.issuer, {"grants": ["echo-only"], "bearer": "soak-job", "ttl": "1h"})
    intercepted_with(out["token"])
    admin("revoke", args.issuer, {"revocation_id": out["revocation_ids"][0]})


def intercepted_with(token):
    s = connect_tunnel("127.0.0.1", args.tls_port, token)
    t = TLS.wrap_socket(s, server_hostname="127.0.0.1")
    try:
        t.sendall(f"GET /echo HTTP/1.1\r\nHost: 127.0.0.1:{args.tls_port}\r\n\r\n".encode())
        read_response(t.makefile("rb"))
    finally:
        t.close()


def held():
    body = json.dumps({"n": random.random(), "pad": "x" * 4096}).encode()
    s = connect_tunnel("127.0.0.1", args.tls_port, args.held_token)
    t = TLS.wrap_socket(s, server_hostname="127.0.0.1")
    try:
        t.sendall((f"POST /echo HTTP/1.1\r\nHost: 127.0.0.1:{args.tls_port}\r\n"
                   f"Content-Type: application/json\r\nContent-Length: {len(body)}\r\n\r\n").encode()
                  + body)
        f = t.makefile("rb")
        status = f.readline()
        approval = None
        while True:
            line = f.readline()
            if line in (b"\r\n", b""):
                break
            if line.lower().startswith(b"x-kleis-approval:"):
                approval = line.split(b":", 1)[1].strip().decode()
    finally:
        t.close()
    if approval is None:
        raise IOError(f"not held: {status!r}")
    url = f"{ADMIN}/approvals/{approval}"
    auth = {"Proxy-Authorization": f"Bearer {args.held_token}"}
    urllib.request.urlopen(urllib.request.Request(url, headers=auth), timeout=60).read()
    urllib.request.urlopen(urllib.request.Request(f"{ADMIN}/approvals", headers=auth), timeout=60).read()
    urllib.request.urlopen(urllib.request.Request(url, headers=auth, method="DELETE"), timeout=60).read()


stalled = []


def stall():
    """A CONNECT whose client then says nothing, and a request whose body never comes."""
    s = connect_tunnel("127.0.0.1", args.tls_port, args.echo_token)
    stalled.append(s)
    s = connect_tunnel("127.0.0.1", args.tls_port, args.echo_token)
    t = TLS.wrap_socket(s, server_hostname="127.0.0.1")
    t.sendall(f"POST /echo HTTP/1.1\r\nHost: 127.0.0.1:{args.tls_port}\r\n"
              f"Content-Length: 1000000\r\n\r\npartial".encode())
    stalled.append(t)
    s = connect_tunnel("localhost", args.plain_port, args.echo_token)
    stalled.append(s)


def run(kind, fn):
    try:
        fn()
    except subprocess.CalledProcessError as e:
        note(kind, (e.stderr or b"").decode(errors="replace").strip() or e)
    except Exception as e:
        note(kind, e)


MIX = ([("small", small_requests)] * 10 + [("download", big_download)] * 2
       + [("upload", big_upload)] * 2 + [("passthrough", passthrough)] * 3
       + [("issue", issue_and_revoke)] * 3 + [("held", held)] * 2)

threading.Thread(target=sampler, daemon=True).start()
time.sleep(2)
pool = ThreadPoolExecutor(args.workers)
started = time.time()
warm = samples[-1]
for r in range(args.rounds):
    if r == max(1, args.rounds // 10):
        phase[0] = "load"
        warm = samples[-1]
    jobs = [pool.submit(run, kind, fn) for kind, fn in random.sample(MIX, len(MIX))]
    if r % 10 == 0:
        jobs.append(pool.submit(run, "push", git_push))
    for _ in range(args.stalled):
        if r % 5 == 0:
            jobs.append(pool.submit(run, "stall", stall))
    for j in jobs:
        j.result()
    if r % 20 == 0:
        last = samples[-1]
        print(f"round {r}: rss {last['rss_kb'] // 1024} MiB, threads {last['threads']}, "
              f"fds {last['fds']}, {len(stalled)} silent connections", flush=True)
loaded = time.time() - started
end_of_load = samples[-1]
peak = max(s["rss_kb"] for s in samples)
phase[0] = "settle"
time.sleep(args.settle)
before_close = samples[-1]
for s in stalled:
    try:
        s.close()
    except Exception:
        pass
time.sleep(5)
settled = samples[-1]
stop_sampling.set()

with open(args.csv, "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=["t", "phase", "rss_kb", "hwm_kb", "threads", "fds"])
    w.writeheader()
    w.writerows(samples)


def show(name, s):
    print(f"  {name:<34} rss {s['rss_kb'] / 1024:7.1f} MiB   threads {s['threads']:5}   fds {s['fds']:5}")


print(f"\n{args.rounds} rounds in {loaded:.0f}s; {len(stalled)} silent connections left open")
show("warm (after 10% of the rounds)", warm)
show("end of load", end_of_load)
show(f"idle {args.settle}s, silent ones still open", before_close)
show("settled (silent ones closed)", settled)
print(f"  {'peak':<34} rss {peak / 1024:7.1f} MiB")
for kind, (n, last) in sorted(errors.items()):
    print(f"  errors {kind}: {n} (last: {last})")
