"""What tests/tlasm.py cannot reach of the npm package's tlasm, which reads git
itself (javascript/git.js): https, from git's own http-backend; packed
repositories; a server of protocol version 0; and corrupt data.

usage: tlasm_js.py MANYAN
"""
import http.server
import os
import random
import shutil
import ssl
import subprocess
import sys
import tempfile
import threading
from pathlib import Path

import tlasm
from tlasm import Project, Repo, check, module

ROOT = Path(__file__).resolve().parent.parent
COMMANDS = ["node", str(ROOT / "javascript" / "tlasm-cli.js")]


class Server(http.server.BaseHTTPRequestHandler):
    """git http-backend over the repositories of root."""
    root = None
    version0 = False   # take no Git-Protocol, as an old server
    no_commits = False   # refuse a commit asked by its id, as some servers do
    asked = []

    def log_message(self, *args):
        pass

    def answer(self, status, kind, body):
        self.send_response(status)
        self.send_header("Content-Type", kind)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        self.cgi(b"")

    def do_POST(self):
        self.cgi(self.rfile.read(int(self.headers["Content-Length"])))

    def cgi(self, body):
        Server.asked.append((self.path, body))
        if Server.no_commits and b"deepen 1" in body:
            line = b"ERR upload-pack: not our ref\n"
            return self.answer(200, "application/x-git-upload-pack-result", b"%04x" % (len(line) + 4) + line)
        path, _, query = self.path.partition("?")
        env = dict(tlasm.ENV, GIT_PROJECT_ROOT=str(self.root), GIT_HTTP_EXPORT_ALL="1", PATH_INFO=path,
                   QUERY_STRING=query, REQUEST_METHOD=self.command, CONTENT_LENGTH=str(len(body)),
                   CONTENT_TYPE=self.headers.get("Content-Type", ""), GIT_PROTOCOL="" if Server.version0 else self.headers.get("Git-Protocol", ""))
        out = subprocess.run(["git", "http-backend"], input=body, env=env, capture_output=True, check=True).stdout
        head, _, data = out.partition(b"\r\n\r\n")
        headers = dict(line.split(": ", 1) for line in head.decode().split("\r\n"))
        self.answer(int(headers.get("Status", "200").split()[0]), headers.get("Content-Type", "text/plain"), data)


def serve(root, tmp):
    """An https server of root's repositories: its URL, and its certificate."""
    cert, key = tmp / "cert.pem", tmp / "key.pem"
    subprocess.run(["openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "1", "-subj", "/CN=localhost",
                    "-addext", "subjectAltName=DNS:localhost", "-keyout", str(key), "-out", str(cert)],
                   check=True, capture_output=True)
    Server.root = root
    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Server)
    context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    context.load_cert_chain(cert, key)
    server.socket = context.wrap_socket(server.socket, server_side=True)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return f"https://localhost:{server.server_address[1]}", cert


def history(base, name):
    """A package of two releases and a commit past them, its file long enough
    that git packs the releases as deltas."""
    repo = Repo(base, name)
    body = "".join(f"Op{i} == {i}\n" for i in range(400))
    old = repo.commit({"Lib.tla": module("Lib", body), "other/Deep.tla": module("Deep")}, "v1.0.0")
    repo.commit({"Lib.tla": module("Lib", body + "New == 1")}, "v1.1.0", annotated=True)
    repo.commit({"Lib.tla": module("Lib", body + "Newer == 2")})
    return repo, old


def https(manyan, base, v0=False):
    base.mkdir()
    served = base / "served"
    served.mkdir()
    lib, old = history(served, "lib")
    before = tlasm.ENV, tlasm.SHIM
    url, cert = serve(served, base)
    env = dict(tlasm.ENV, SSL_CERT_FILE=str(cert), GIT_SSL_CAINFO=str(cert))
    for k in ["https_proxy", "HTTPS_PROXY", "all_proxy", "ALL_PROXY"]:
        env.pop(k, None)
    tlasm.ENV = env
    command, shim = tlasm.SHIM
    tlasm.SHIM = command, dict(shim, SSL_CERT_FILE=str(cert), **{k: "" for k in ["https_proxy", "HTTPS_PROXY", "all_proxy", "ALL_PROXY"]})
    remote = f"{url}/lib.git"
    for no_commits in False, True:
        Server.no_commits, Server.asked = no_commits, []
        p = Project(manyan, base, f"p{int(no_commits)}")
        p.run("-add", remote, says=["installed 1 package", "+ lib v1.1.0"])
        shutil.rmtree(p.dir / "tlasm_modules")
        p.run("-sync", "-frozen", says=["installed 1 package"])
        p.manifest({"lib": {"git": remote, "commit": old}})
        p.run("-sync", says=["installed 1 package"])
        check("Newer" not in (p.dir / "tlasm_modules" / "Lib.tla").read_text(), "not the pinned commit")
        check(any(b"command=ls-refs" in body for _, body in Server.asked) != v0, f"the protocol's version, not {0 if v0 else 2}")
    p.run("-add", f"{url}/none.git", status=255, says=[f"tlasm: cannot read {url}/none.git"])
    Server.no_commits = False
    tlasm.ENV, tlasm.SHIM = before


def https_v0(manyan, base):
    """The same of a server that answers in version 0."""
    Server.version0 = True
    try:
        https(manyan, base, v0=True)
    finally:
        Server.version0 = False


def packed(manyan, base):
    """Packfiles, deltas in them, packed-refs, and a repository of a clone."""
    base.mkdir()
    lib, old = history(base, "lib")
    lib.git("gc", "-q", "--aggressive", cwd=lib.bare)
    check(list((lib.bare / "objects" / "pack").glob("*.pack")) and (lib.bare / "packed-refs").exists(), "not packed")
    for i, url in enumerate([lib.url, f"file://{lib.work}"]):
        p = Project(manyan, base, f"p{i}", {"lib": {"git": url, "commit": old}})
        p.run("-sync", says=["installed 1 package"])
        p.run("-add", url, says=["lib"])


def installed_ssh(manyan, base):
    """A project installed already syncs as it is, with no ssh to run."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib")}, "v1.0.0")
    p = Project(manyan, base, "installed", {"lib": {"git": lib.url, "version": "1"}})
    p.run("-sync")
    for name in ["tlasm.json", "tlasm.lock"]:
        (p.dir / name).write_text((p.dir / name).read_text().replace(lib.url, "git@example.invalid:o/lib.git"))
    command, env = tlasm.SHIM
    r = subprocess.run([*command, "-sync"], cwd=p.dir, env=dict(env, PATH=env["PATH"].split(os.pathsep)[0]),
                       capture_output=True, text=True, timeout=60)
    check(not r.returncode and "1 package up to date" in r.stdout, f"an installed ssh project:\n{r.stdout}{r.stderr}")


def copies(manyan, base):
    """Where no symlink can be made, as on Windows, a member's files are copies."""
    base.mkdir()
    refuse = base / "refuse.cjs"
    refuse.write_text('require("fs").symlinkSync = () => { throw new Error("no symlinks"); };\n')
    p = Project(manyan, base, "repo")
    (p.dir / "lib").mkdir()
    (p.dir / "tlasm.json").write_text('{"tlasm": 2, "workspace": {"members": ["lib"]}, "dependencies": {"lib": {"path": "lib"}}}')
    (p.dir / "lib" / "tlasm.json").write_text('{"tlasm": 1, "name": "lib"}')
    (p.dir / "lib" / "Lib.tla").write_text(module("Lib"))
    command, env = tlasm.SHIM

    def run(*args, says, status=0):
        r = subprocess.run([*command, *args], cwd=p.dir, env=dict(env, NODE_OPTIONS=f"--require {refuse}"),
                           capture_output=True, text=True, timeout=60)
        check(r.returncode == status and says in r.stdout + r.stderr, f"{args} with no symlinks:\n{r.stdout}{r.stderr}")

    copy = p.dir / "tlasm_modules" / "Lib.tla"
    told = "copied tlasm_modules/Lib.tla, as this system makes no symlink: run manyan -sync after editing lib"
    run("-sync", says=told)
    check(not copy.is_symlink() and copy.read_text() == module("Lib"), "not a copy")
    run("-sync", says="1 package up to date")
    (p.dir / "lib" / "Lib.tla").write_text(module("Lib", "One == 1"))
    run("-sync", "-frozen", says="do not have tlasm.lock's hash", status=255)
    run("-sync", says=told)
    check(copy.read_text() == module("Lib", "One == 1"), "a copy not renewed")


def as_c(manyan, base):
    """What is not the type it should be: the exit status and message of C's."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib")}, "v1.0.0")
    nulls = Repo(base, "nulls")
    nulls.commit({"N.tla": module("N")}, "v1.0.0", modules=["N.tla"])

    def same(p, *args):
        command, env = tlasm.SHIM
        got = [subprocess.run([*c, *args], cwd=p.dir, env=e, capture_output=True, text=True, timeout=60)
               for c, e in [([manyan], tlasm.ENV), (command, env)]]
        a, b = [(r.returncode, r.stderr if r.returncode else r.stdout) for r in got]
        check(a == b, f"{args} of {p.dir.name}: C gives {a}, js {b}")
        check(a[0] == 255, f"{args} of {p.dir.name}: {a}")

    same(Project(manyan, base, "given", {"a": {"git": nulls.url, "version": "1", "modules": None}}), "-sync")
    for key in "dependencies", "devDependencies":
        p = Project(manyan, base, f"root-{key}")
        (p.dir / "tlasm.json").write_text('{"tlasm": 1, "%s": null}' % key)
        same(p, "-sync")
    p = Project(manyan, base, "member")
    (p.dir / "lib").mkdir()
    (p.dir / "tlasm.json").write_text('{"tlasm": 2, "workspace": {"members": ["lib"]}}')
    (p.dir / "lib" / "tlasm.json").write_text('{"tlasm": 1}')
    p.run("-sync")
    for table in '["x"]', '"x"':
        (p.dir / "lib" / "tlasm.json").write_text('{"tlasm": 1, "dependencies": %s}' % table)
        same(p, "-sync")


def locked(p):
    """What p's lock pins and its directory holds, but where from."""
    entry = p.read("tlasm.lock")["packages"]["lib"]
    return {k: v for k, v in entry.items() if k != "git"}, {f.name: f.read_bytes() for f in (p.dir / "tlasm_modules").iterdir()}


def corrupt(manyan, base):
    """Damaged objects and indexes are errors, never a crash."""
    base.mkdir()
    lib, old = history(base, "lib")
    good = Project(manyan, base, "good", {"lib": {"git": lib.url, "version": "1"}})
    good.run("-sync")
    want = locked(good)
    loose = base / "loose.git"
    shutil.copytree(lib.bare, loose)
    lib.git("gc", "-q", cwd=lib.bare)
    rng = random.Random(1)
    for i in range(400):
        source = loose if i % 3 == 0 else lib.bare
        repo = base / f"r{i}.git"
        shutil.copytree(source, repo)
        victims = sorted(f for f in (repo / "objects").rglob("*") if f.is_file() and f.stat().st_size)
        victim = rng.choice(victims)
        data = bytearray(victim.read_bytes())
        for _ in range(rng.randint(1, 8)):
            data[rng.randrange(len(data))] = rng.randrange(256)
        if i % 5 == 0:
            data = data[:rng.randrange(len(data))]
        victim.chmod(0o644)
        victim.write_bytes(data)
        p = Project(manyan, base, f"p{i}", {"lib": {"git": f"file://{repo}", "version": "1"}})
        command, env = tlasm.SHIM
        r = subprocess.run([*command, "-sync"], cwd=p.dir, env=env, capture_output=True, text=True, timeout=60)
        out = r.stdout + r.stderr
        check(r.returncode in (0, 255) and "\n    at " not in out, f"{victim.name} of r{i}: exit {r.returncode}:\n{out}")
        check(r.returncode == 0 or "tlasm: " in out, f"r{i}: no tlasm error:\n{out}")
        # what damage goes unseen changes nothing that is locked or installed
        check(r.returncode or locked(p) == want, f"{victim.name} of r{i}: other content, and no error:\n{out}")


def cli(manyan, base):
    """The commands as npm's users run them."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib")}, "v1.0.0")
    p = Project(manyan, base, "p")
    for args, says in [(("-add", lib.url), "installed 1 package"), (("-lock",), "up to date"), (("-sync",), "up to date"),
                       (("-remove", "lib"), "installed 0 packages")]:
        r = subprocess.run(["node", str(ROOT / "javascript" / "cli.js"), *args], cwd=p.dir, env=tlasm.SHIM[1],
                           capture_output=True, text=True, timeout=60)
        check(not r.returncode and says in r.stdout, f"cli.js {args}:\n{r.stdout}{r.stderr}")


def main():
    manyan = str(Path(sys.argv[1]).resolve())
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp).resolve()
        tlasm.use_shim("js", tmp)
        for test in [cli, as_c, copies, packed, installed_ssh, corrupt, https, https_v0]:
            test(manyan, tmp / test.__name__)
    print("tlasm_js.py: passed")


if __name__ == "__main__":
    main()
