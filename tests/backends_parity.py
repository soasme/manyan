"""A language package's -backend against the C manyan's, byte for byte
(https://github.com/soasme/manyan/issues/1013): each scenario runs once with
each, in the same directory, against the same releases, and what they print on
stdout, their `manyan:` and `tlasm:` lines, their statuses, what the checker
got, the cache and the tlasm.json must be equal. The releases are served over
HTTPS from this machine, with a CA made here (CURL_CA_BUNDLE), as manyan takes
no http://. curl and tar on PATH fail for the package.

usage: backends_parity.py MANYAN COMMAND [ARG...]
"""
import gzip
import hashlib
import io
import json
import os
import re
import select
import shutil
import socket
import ssl
import subprocess
import sys
import tarfile
import tempfile
import threading
import unicodedata
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

from backends import FAKE, TARGET, check, no_curl_no_tar


def certificate(where):
    """A CA and a server certificate it signed, for localhost."""
    def openssl(*args):
        subprocess.run(["openssl", *args], cwd=where, check=True, capture_output=True)
    (where / "ca.cnf").write_text("[req]\ndistinguished_name=dn\nprompt=no\nx509_extensions=ca\n[dn]\nCN=test CA\n"
                                  "[ca]\nbasicConstraints=critical,CA:true\nkeyUsage=critical,keyCertSign\nsubjectKeyIdentifier=hash\n")
    (where / "leaf.ext").write_text("basicConstraints=CA:false\nsubjectAltName=DNS:localhost\n"
                                    "extendedKeyUsage=serverAuth\nauthorityKeyIdentifier=keyid\n")
    rsa = ["-newkey", "rsa:2048", "-nodes"]   # LibreSSL writes an EC key no client takes
    openssl("req", "-x509", *rsa, "-keyout", "ca.key", "-out", "ca.pem", "-days", "2", "-config", "ca.cnf")
    openssl("req", "-new", *rsa, "-keyout", "leaf.key", "-out", "leaf.csr", "-subj", "/CN=localhost")
    openssl("x509", "-req", "-in", "leaf.csr", "-CA", "ca.pem", "-CAkey", "ca.key", "-CAcreateserial", "-out", "leaf.pem",
            "-days", "2", "-extfile", "leaf.ext")


class Server(BaseHTTPRequestHandler):
    """The files under root; /to/PATH redirects to /PATH, /down/PATH to it over http://."""
    root = None

    def do_GET(self):
        kind, _, rest = self.path[1:].partition("/")
        if kind in ("to", "down"):
            where = f"http://{self.headers['Host']}/{rest}" if kind == "down" else f"/{rest}"
            self.send_response(302)
            self.send_header("Location", where)
            self.send_header("Content-Length", "0")
            return self.end_headers()
        file = self.root / self.path[1:]
        if not file.is_file():
            return self.send_error(404)
        data = file.read_bytes()
        self.send_response(200)
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def log_message(self, *args):
        pass


def serve(cert):
    server = ThreadingHTTPServer(("127.0.0.1", 0), Server)
    context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    context.load_cert_chain(cert / "leaf.pem", cert / "leaf.key")
    server.socket = context.wrap_socket(server.socket, server_side=True)
    server.handle_error = lambda *args: None   # a client that refuses hangs up
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return server.server_address[1]


def proxy(to, tunnels):
    """An HTTP proxy that takes each CONNECT to the server at port to."""
    listener = socket.create_server(("127.0.0.1", 0))

    def tunnel(client):
        with client, socket.create_connection(("127.0.0.1", to)) as server:
            head = b""
            while b"\r\n\r\n" not in head:
                got = client.recv(4096)
                if not got:
                    return
                head += got
            tunnels.append(head.split(b" ")[1].decode())
            client.sendall(b"HTTP/1.1 200 Connection established\r\n\r\n")
            peer = {client: server, server: client}
            while True:
                for s in select.select([*peer], [], [], 60)[0]:
                    data = s.recv(65536)
                    if not data:
                        return
                    peer[s].sendall(data)

    def accept():
        while True:
            client = listener.accept()[0]
            threading.Thread(target=tunnel, args=(client,), daemon=True).start()

    threading.Thread(target=accept, daemon=True).start()
    return listener.getsockname()[1]


class World:
    """One scenario's directory, its releases served, and what a command did there."""

    def __init__(self, command, base, port, env):
        self.command, self.base, self.port, self.env = command, base, port, env
        self.url = f"https://localhost:{port}"
        self.transcript = []
        self.proj = base / "proj"
        self.home = base / "home"
        (self.proj / "spec").mkdir(parents=True)
        (self.proj / "spec/Spec.tla").write_text("")
        (base / "www").mkdir()
        (base / "tmp").mkdir()

    def archive(self, name, version, extra=(), run=("{module}",), marker="", bin=True):
        """name's fake as a .tar.gz served, and its index entry. extra: (name, type, linkname or data)."""
        file = f"{name}-{version}{marker}.tar.gz"
        raw = io.BytesIO()
        with tarfile.open(fileobj=raw, mode="w") as t:
            def add(member, data=b"", mode=0o644, type=tarfile.REGTYPE, link=""):
                info = tarfile.TarInfo(member)
                info.size, info.mode, info.type, info.linkname, info.mtime = len(data), mode, type, link, 0
                t.addfile(info, io.BytesIO(data))
            add(f"{name}/", mode=0o755, type=tarfile.DIRTYPE)
            if bin:
                add(f"{name}/bin/{name}", FAKE.encode() + f"# {marker}\n".encode(), 0o755)
            add(f"{name}/checker.json", json.dumps({"checker": name, "version": version, "run": list(run)}).encode())
            for member, type, what in extra:
                if type == tarfile.REGTYPE:
                    add(member, what)
                else:
                    add(member, type=type, link=what)
        data = gzip.compress(raw.getvalue(), mtime=0)   # the same bytes in both worlds
        (self.base / "www" / file).write_bytes(data)
        return {"checker": name, "version": version, "target": TARGET, "url": f"{self.url}/{file}",
                "sha256": hashlib.sha256(data).hexdigest()}

    def index(self, *entries, release="20261223", path="latest/index.json"):
        file = self.base / "www" / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(json.dumps({"release": release, "artifacts": list(entries)}))

    def versions(self, checkers):
        (self.base / "www/latest").mkdir(exist_ok=True)
        (self.base / "www/latest/versions.json").write_text(
            checkers if isinstance(checkers, str) else json.dumps({"format": 1, "checkers": checkers}))

    def manifest(self, text):
        (self.proj / "tlasm.json").write_text(text if isinstance(text, str) else json.dumps(text))

    def run(self, *args, cwd="proj", **env):
        log = self.base / "fake.log"
        log.unlink(missing_ok=True)
        env = {**self.env, "MANYAN_HOME": str(self.home), "TMPDIR": str(self.base / "tmp"), "FAKE_LOG": str(log),
               "MANYAN_BACKENDS_INDEX": f"{self.url}/latest/index.json", "MANYAN_BACKENDS_RELEASES": f"{self.url}/releases", **env}
        env = {k: v for k, v in env.items() if v is not None}
        p = subprocess.run([*self.command, *args], cwd=self.base / cwd, env=env, capture_output=True, timeout=120)

        def mask(text):
            return re.sub(r"\.tmp(-[^/ \n]{6}|\d+)", ".tmp*", text.replace(str(self.port), "PORT"))
        err = [x for x in mask(p.stderr.decode(errors="replace")).split("\n") if x.startswith(("manyan:", "tlasm:", "usage:"))]
        self.transcript.append({
            "args": args, "status": p.returncode, "stdout": mask(p.stdout.decode(errors="replace")), "stderr": err,
            "checker got": mask(log.read_text()) if log.exists() else None,
            "cache": self.tree(self.home), "scratch": sorted(x.name for x in (self.base / "tmp").iterdir()),
            "manifests": {str(x.relative_to(self.base)): mask(x.read_bytes().decode("latin1")) for x in sorted(self.base.rglob("tlasm.json*"))},
        })
        return p

    def tree(self, top):
        seen = []
        for where, dirs, files in os.walk(top):
            for name in dirs + files:
                path = Path(where) / name
                # macOS's tar writes names decomposed, to a file system that takes either form
                rel = unicodedata.normalize("NFC", str(path.relative_to(top)))
                if path.is_symlink():
                    seen.append((rel, "link", os.readlink(path)))
                elif path.is_dir():
                    seen.append((rel, "dir", ""))
                else:
                    data = path.read_bytes().replace(str(self.port).encode(), b"PORT")
                    seen.append((rel, "exec" if path.stat().st_mode & 0o100 else "file", data.decode("latin1")))
        return sorted(seen)


def install_run_remove(w):
    w.index(w.archive("tlc", "1.0.0"), w.archive("tlc", "2.0.0"), w.archive("dive", "0.2.1", run=["check", "{module}", "--config", "{config}"]))
    w.run("-backend-list", "-all")
    w.run("-backend", "tlc", "spec/Spec")
    w.run("-backend", "tlc@2.0.0", "-workers", "2", "-noTE", "spec/Spec", FAKE_STATUS="12", FAKE_OUT="out")
    w.run("-backend", "tlc", "spec/Spec", FAKE_STATUS="3")
    w.run("-backend", "tlc", "spec/Spec", FAKE_SIGNAL="KILL")
    w.run("-backend", "tlc", "-jit", "spec/Spec")
    w.run("-backend-install", "dive")
    w.run("-backend-install", "dive")
    w.run("-backend", "dive", "-workers", "2", "spec/Spec")
    w.run("-backend-list")
    w.run("-backend-list", "-all")
    w.run("-backend-remove", "tlc@1.0.0")
    w.run("-backend-remove", "tlc@1.0.0")
    w.run("-backend-remove", "tlc")
    w.run("-backend-remove", "nope@1")


def usage(w):
    w.index()
    for args in (["-backend"], ["-backend", "tlc"], ["-backend", "../x", "Spec"], ["-backend-install"], ["-backend-install", "a@-"],
                 ["-backend-remove", ".x"], ["-backend-nope", "tlc"], ["-backend-list", "tlc"], ["-backend-pin", "a", "b"]):
        w.run(*args)


def refused(w):
    good = w.archive("tlc", "1.0.0")
    w.index(dict(good, sha256="0" * 64))
    w.run("-backend-install", "tlc")   # a sha256 mismatch
    w.index(good)
    w.run("-backend-install", "tlc@3.0.0")   # a missing version, and no versions.json
    w.run("-backend-install", "nope")
    w.index(w.archive("evil", "1.0.0", extra=[("evil/../escape", tarfile.REGTYPE, b"x")]))
    w.run("-backend-install", "evil")   # path traversal
    check(not (w.home / "backends/evil").exists(), "installed an archive with ..")
    w.index(w.archive("evil", "2.0.0", extra=[("other/file", tarfile.REGTYPE, b"x")]))
    w.run("-backend-install", "evil")
    outside = w.base / "outside"
    outside.mkdir()
    w.index(w.archive("evil", "3.0.0", extra=[("evil/out", tarfile.SYMTYPE, str(outside)), ("evil/out/file", tarfile.REGTYPE, b"x")]))
    w.run("-backend-install", "evil")
    check(not list(outside.iterdir()), "wrote through a symlink")
    w.index(w.archive("evil", "4.0.0", bin=False))
    w.run("-backend-install", "evil")
    for bad in (dict(good, version="../x"), dict(good, sha256="abc"), dict(good, url="http://localhost/x.tar.gz"),
                dict(good, url=f"{w.url}/none.tar.gz"), dict(good, url=f"{w.url}/down/tlc-1.0.0.tar.gz"),
                {"checker": "tlc"}):
        w.index(bad)
        w.run("-backend-install", "tlc")
    (w.base / "www/latest/index.json").write_text("[]")
    w.run("-backend-install", "tlc")
    w.run("-backend-install", "tlc", MANYAN_BACKENDS_INDEX=f"{w.url}/none.json")


def links(w):
    w.home = w.base / "h\u00f4me dir"
    w.index(w.archive("tlc", "1.0.0", extra=[("tlc/lib/a", tarfile.REGTYPE, b"a"), ("tlc/lib/b", tarfile.SYMTYPE, "a"),
                                              ("tlc/lib/c", tarfile.LNKTYPE, "tlc/lib/a"), ("tlc/" + "n" * 150, tarfile.REGTYPE, b"long"),
                                              ("tlc/lib/\u00e9t\u00e9", tarfile.REGTYPE, b"accent")]))
    w.run("-backend-install", "tlc")


def redirect_and_proxy(w, tunnels, proxy_port):
    w.index(dict(w.archive("tlc", "1.0.0"), url=f"{w.url}/to/tlc-1.0.0.tar.gz"))
    w.run("-backend-install", "tlc", MANYAN_BACKENDS_INDEX=f"{w.url}/to/latest/index.json")
    w.run("-backend-remove", "tlc")
    w.index(w.archive("tlc", "1.0.0"))
    before = len(tunnels)
    w.run("-backend-install", "tlc", https_proxy=f"http://127.0.0.1:{proxy_port}")
    check(len(tunnels) == before + 2, f"not through the proxy: {tunnels}")
    w.run("-backend-remove", "tlc")
    w.run("-backend-install", "tlc", https_proxy="http://127.0.0.1:1")   # no proxy there
    w.run("-backend-install", "tlc", https_proxy="http://127.0.0.1:1", no_proxy="localhost")


def pins(w):
    here = w.archive("tlc", "1.0.0")
    linux = {**here, "target": "other-os", "sha256": "a" * 64}
    w.index(here, linux)
    w.manifest({"tlasm": 1, "backends": {"tlc": "1.0.0"}})
    w.run("-backend", "tlc", "spec/Spec")   # the pin's warning, before installing
    w.run("-backend", "tlc", "spec/Spec")
    w.run("-backend-pin", "tlc@1.0.0", cwd="proj/spec")
    w.run("-backend", "tlc", "spec/Spec")
    w.run("-backend", "tlc", "proj/spec/Spec", cwd=".")
    w.manifest('{"tlasm":1,"name":"p\\u00e9 \\u0001\\/","x":[1e400,9007199254740993,true,null],"e":{},"a":[],"o":[{"k":1}],\n'
               '  "backends":{"other":"9","tlc":{"version":"1.0.0","sha256":{"z":"%s"}}}}' % ("c" * 64))
    w.run("-backend-pin", "tlc")
    w.index(here, {**linux, "sha256": "b" * 64})
    w.run("-backend-pin", "tlc")   # another system's archive changed: left as it was
    w.run("-backend-pin", "tlc@1.0.0", MANYAN_BACKENDS_INDEX=f"{w.url}/none.json", MANYAN_BACKENDS_RELEASES=f"{w.url}/none")
    (w.proj / "tlasm.json").unlink()
    w.run("-backend-pin", "tlc")
    for text in ['[]', '{"tlasm": 2}', '{}', '{"tlasm":1,"backends":[]}', '{"tlasm":1,"backends":{"tlc":1}}',
                 '{"tlasm":1,"backends":{"tlc":{"version":"1.0.0","release":"../x"}}}',
                 # not JSON, as main's json_valid has it (#349)
                 '{"tlasm":1,}', '{"tlasm":1,"backends":{"tlc":"1.0.0",}}', '{"tlasm":1,"x":[1,]}',
                 '{"tlasm":1,"x":[1 2]}', '{"tlasm":1,,"x":1}', '{"tlasm":0x1}', '{"tlasm":1,"x":nan}',
                 '{"tlasm":1,"x":01}', '{"tlasm":1,"x":1.}', '{"tlasm":1,"x":+1}', '{"tlasm":1,"x":"a\\q"}',
                 '{"tlasm":1,"x":"\t"}', '{"tlasm":1} x', '\ufeff{"tlasm":1}',
                 '{"tlasm":1,"x":%s}' % ("[" * 65 + "]" * 65),
                 # and JSON
                 '{"tlasm":1,"x":%s}' % ("[" * 64 + "]" * 64), '{"tlasm":1}\0 x', '{"tlasm":1,"x":-0.5e+3}']:
        w.manifest(text)
        w.run("-backend", "tlc", "spec/Spec")
        w.run("-backend-pin", "tlc@1.0.0")
    w.manifest({"tlasm": 1, "backends": {"tlc": {"version": "1.0.0", "release": "20261223", "sha256": {TARGET: "2" * 64}}}})
    w.run("-backend", "tlc", "spec/Spec")   # installed, and not the pin's
    w.run("-backend-remove", "tlc")
    w.run("-backend", "tlc", "spec/Spec")   # in the index, and not the pin's


def old_versions(w):
    """A version the latest release no longer has, by versions.json (#951)."""
    old = w.archive("tlc", "0.9.0")
    w.index(old, release="20261201", path="releases/20261201/index.json")
    w.index(w.archive("tlc", "1.0.0"))
    w.manifest({"tlasm": 1, "backends": {"tlc": "0.9.0"}})
    w.run("-backend", "tlc", "spec/Spec")
    w.versions("{")
    w.run("-backend", "tlc", "spec/Spec")
    w.versions({"tlc": {"0.9.0": [{"release": "20261201", "sha256": {TARGET: old["sha256"]}}]}})
    w.run("-backend", "tlc", "spec/Spec")
    w.run("-backend-remove", "tlc")
    w.run("-backend-install", "tlc@0.9.0")
    w.run("-backend-install", "tlc@0.8.0")
    w.run("-backend-pin", "tlc@0.9.0")
    w.run("-backend-pin", "tlc@0.9.0")


def main():
    manyan, command = str(Path(sys.argv[1]).resolve()), [str(Path(a).resolve()) if os.path.exists(a) else a for a in sys.argv[2:]]
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp).resolve()
        certificate(tmp)
        port = serve(tmp)
        tunnels = []
        proxy_port = proxy(port, tunnels)
        env = {k: v for k, v in os.environ.items() if not re.match(r"(?i)(https?|all|no)_proxy$|MANYAN_|FAKE_|XDG_DATA_HOME$|SSL_CERT_", k)}
        env["CURL_CA_BUNDLE"] = str(tmp / "ca.pem")
        stubbed = dict(env, PATH=f"{no_curl_no_tar(tmp)}{os.pathsep}{env['PATH']}")
        base = tmp / "w"
        failed = []
        # each scenario, and what manyan must have printed in it: equal failures prove nothing
        for scenario, proof in [(install_run_remove, "running tlc"), (usage, "usage:"), (refused, "not the index's"), (links, "installing"),
                                (redirect_and_proxy, "installing"), (pins, "running tlc"), (old_versions, "running tlc")]:
            did = []
            for cmd, e in ([manyan], env), (command, stubbed):
                shutil.rmtree(base, ignore_errors=True)
                base.mkdir()
                Server.root = base / "www"
                w = World(cmd, base, port, e)
                scenario(w, *([tunnels, proxy_port] if scenario is redirect_and_proxy else []))
                did.append(w.transcript)
            said = [r for r in did[0] if any(proof in x for x in r["stderr"])]
            check(said and (proof in ("usage:", "not the index's") or any(r["status"] == 0 for r in said)),
                  f"{scenario.__name__}: manyan itself did not get to {proof!r}: {did[0]}")
            for i, (want, got) in enumerate(zip(*did)):
                if want != got:
                    print(f"{scenario.__name__}, run {i}, {' '.join(want['args'])}:")
                    for key in want:
                        if want[key] != got[key]:
                            print(f"  {key}:\n    manyan:  {want[key]!r}\n    package: {got[key]!r}")
                    failed.append(scenario.__name__)
                    break
            else:
                print(f"{scenario.__name__}: {len(did[0])} runs equal", flush=True)
        if failed:
            sys.exit(f"backends_parity.py: FAILED: {', '.join(failed)}")
    print("backends_parity.py: passed")


if __name__ == "__main__":
    main()
