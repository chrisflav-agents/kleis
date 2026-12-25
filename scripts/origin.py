#!/usr/bin/env python3
"""A tiny origin for the integration test.

Two jobs: echo back what it received, so the test can prove the credential
arrived and the client's own Authorization did not; and serve a git repository
over smart HTTP via `git http-backend`, so the test can prove a real `git push`
survives the proxy.
"""
import json, os, ssl, subprocess, sys
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

REPO_ROOT = sys.argv[2] if len(sys.argv) > 2 else "/tmp"

# The fake GitHub App's installations, by owner, and how often each was looked up.
INSTALLATIONS = {"acme": 11, "beta": 22}
LOOKUPS = {}


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *args):
        pass

    def _body(self):
        """The request body.  Chunked framing is read the lenient way some servers do --
        any whitespace-only line ends the trailers -- and kept as it arrived, so the
        test can see the framing kleis sent and that nothing was hidden in it."""
        self.raw_body = None
        if "chunked" in (self.headers.get("Transfer-Encoding") or "").lower():
            raw, body = b"", b""
            while True:
                line = self.rfile.readline()
                raw += line
                size = int(line.split(b";")[0].strip() or b"0", 16)
                if size == 0:
                    while True:
                        t = self.rfile.readline()
                        raw += t
                        if not t.strip():
                            break
                    break
                data = self.rfile.read(size)
                raw += data
                body += data
                raw += self.rfile.readline()
            self.raw_body = raw
            return body
        n = int(self.headers.get("Content-Length") or 0)
        return self.rfile.read(n) if n else b""

    def _echo(self, body):
        payload = json.dumps({
            "method": self.command,
            "path": self.path,
            "headers": {k.lower(): v for k, v in self.headers.items()},
            "body": body.decode("utf-8", "replace"),
            "raw": None if self.raw_body is None else self.raw_body.decode("latin1"),
        }).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def _git(self, body):
        env = dict(os.environ)
        env.update({
            "GIT_PROJECT_ROOT": REPO_ROOT,
            "GIT_HTTP_EXPORT_ALL": "1",
            "REQUEST_METHOD": self.command,
            "PATH_INFO": self.path.split("?")[0],
            "QUERY_STRING": self.path.split("?")[1] if "?" in self.path else "",
            "CONTENT_TYPE": self.headers.get("Content-Type", ""),
            "CONTENT_LENGTH": str(len(body)),
            "REMOTE_USER": "tester",
            "REMOTE_ADDR": "127.0.0.1",
            "SERVER_PROTOCOL": "HTTP/1.1",
            "GIT_COMMITTER_NAME": "origin",
            "GIT_COMMITTER_EMAIL": "origin@test",
        })
        proc = subprocess.run(["git", "http-backend"], input=body,
                              capture_output=True, env=env)
        head, _, payload = proc.stdout.partition(b"\r\n\r\n")
        status, headers = 200, []
        for line in head.decode("latin1").split("\r\n"):
            if not line:
                continue
            name, _, value = line.partition(":")
            value = value.strip()
            if name.lower() == "status":
                status = int(value.split()[0])
            else:
                headers.append((name, value))
        self.send_response(status)
        for name, value in headers:
            self.send_header(name, value)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def _json(self, status, obj):
        payload = json.dumps(obj).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def _github_app(self):
        """A stand-in for the GitHub App endpoints kleis calls: where an App is
        installed, and an installation token. Counts the lookups per owner, so the
        test can tell a cached answer from a fresh one."""
        parts = self.path.split("?")[0].strip("/").split("/")
        if parts[:1] == ["lookups"]:
            return self._json(200, LOOKUPS)
        if len(parts) == 3 and parts[0] in ("orgs", "users") and parts[2] == "installation":
            if parts[0] == "orgs":
                LOOKUPS[parts[1]] = LOOKUPS.get(parts[1], 0) + 1
            if parts[0] == "orgs" and parts[1] in INSTALLATIONS:
                return self._json(200, {"id": INSTALLATIONS[parts[1]]})
            return self._json(404, {"message": "Not Found"})
        if len(parts) == 4 and parts[0] == "app" and parts[3] == "access_tokens":
            if self.headers.get("Authorization", "").count(".") != 2:
                return self._json(401, {"message": "no JWT"})
            LOOKUPS[f"mint-{parts[2]}"] = LOOKUPS.get(f"mint-{parts[2]}", 0) + 1
            return self._json(201, {"token": f"inst-{parts[2]}"})
        return None

    def _dispatch(self):
        body = self._body()
        if self.path.split("/")[1:2] in (["orgs"], ["users"], ["app"], ["lookups"]):
            if self._github_app() is None:
                self._json(404, {"message": "Not Found"})
        elif self.path.startswith("/echo?respond=connection-names-length"):
            # An origin whose Connection field names its own Content-Length: a proxy that
            # honoured it would relay the body with no length, for the client to read as
            # the next response.
            payload = b"hi"
            self.send_response(200)
            self.send_header("Connection", "content-length")
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)
        elif self.path.startswith("/echo?size="):
            # A large answer of a given size, for the soak test (`scripts/soak.py`).
            n = int(self.path.split("=", 1)[1])
            self.send_response(200)
            self.send_header("Content-Type", "application/octet-stream")
            self.send_header("Content-Length", str(n))
            self.end_headers()
            block = b"x" * 65536
            while n > 0:
                self.wfile.write(block[:min(n, len(block))])
                n -= min(n, len(block))
        elif self.path.startswith("/echo?respond=length"):
            # A large upload answered with its length only, for the soak test.
            self._json(200, {"length": len(body)})
        elif self.path.split("?")[0].split("/")[1:2] in (["echo"], ["api"], ["repos"]):
            # `/api/` stands in for the diff-reviewer platform, `/repos/` for GitHub's API.
            self._echo(body)
        else:
            self._git(body)

    do_GET = _dispatch
    do_POST = _dispatch
    do_PUT = _dispatch


class Server(ThreadingHTTPServer):
    def handle_error(self, request, client_address):
        # A client that goes away mid-response is what some tests are about; only a
        # failure of the origin itself is worth a traceback.
        if not isinstance(sys.exc_info()[1], (ConnectionError, ssl.SSLError)):
            super().handle_error(request, client_address)


if __name__ == "__main__":
    # Threaded: a proxy that keeps connections to its origins alive would
    # otherwise hold the only thread on an idle one.
    server = Server(("127.0.0.1", int(sys.argv[1])), Handler)
    # With a certificate and key, serve TLS: that is the case the intercepting
    # mode has to work against, and the proxy verifies this certificate the way
    # it would verify a real origin's.
    if len(sys.argv) > 4:
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        context.load_cert_chain(sys.argv[3], sys.argv[4])
        server.socket = context.wrap_socket(server.socket, server_side=True)
    server.serve_forever()
