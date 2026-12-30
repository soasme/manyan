"""Registries a project names (docs/backend-registry.md), and the rules of
specs/backend-registry on the code: fake checkers served by local https and
http servers, whose logs say what was asked of them and with which password.

usage: backend_registry.py MANYAN

A manyan built with CLI_DEPS=1 trusts only the keychain's certificates on
macOS, so there the cases over https are skipped unless
BACKEND_REGISTRY_CERT names a directory with a trusted cert.pem, and key.pem.
"""
import base64
import hashlib
import http.server
import json
import os
import random
import shutil
import ssl
import subprocess
import sys
import tempfile
import threading
from pathlib import Path

from backends import FAKE, TARGET, Manyan, archive, check
import tmpdirs  # noqa: E402,F401  (#1744)

PASSWORD = "s3cret-Zq9"
AUTH = "Basic " + base64.b64encode(f"ann:{PASSWORD}".encode()).decode()


class Site:
    """A directory served at host; log: each request's path and Authorization."""

    def __init__(self, root, host, cert=None, auth=False, redirect=None):
        root.mkdir(parents=True, exist_ok=True)
        self.root, self.log, self.auth, self.redirect = root, [], auth, redirect
        site = self

        class Handler(http.server.SimpleHTTPRequestHandler):
            def __init__(self, *a, **kw):
                super().__init__(*a, directory=str(site.root), **kw)

            def log_message(self, *a):
                pass

            def do_GET(self):
                site.log.append((self.path, self.headers.get("Authorization")))
                if site.auth and self.headers.get("Authorization") != AUTH:
                    self.send_response(401)
                    self.send_header("WWW-Authenticate", 'Basic realm="r"')
                    self.end_headers()
                elif site.redirect and not self.path.endswith("registry.json"):
                    self.send_response(302)
                    self.send_header("Location", site.redirect.url + self.path.lstrip("/"))
                    self.end_headers()
                else:
                    super().do_GET()

        self.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        if cert:
            ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            ctx.load_cert_chain(*cert)
            self.server.socket = ctx.wrap_socket(self.server.socket, server_side=True)
        self.port = self.server.server_address[1]
        self.url = f"{'https' if cert else 'http'}://{host}:{self.port}/"
        threading.Thread(target=self.server.serve_forever, daemon=True).start()

    def env(self):
        """The variable that gives this registry's password."""
        host = self.url.split("//")[1].rstrip("/")
        return "MANYAN_BACKENDS_AUTH_" + "".join("_" if c in ".-:" else c.upper() for c in host)


def entry(site, name, version, extra=b"", **fields):
    """name's fake in site's directory, and its entry, the URL relative; another
    build (extra) in a file of its own."""
    made = Path(tempfile.mkdtemp(dir=site.root))
    e = archive(made, name, version, extra=extra)
    file = f"{name}-{version}-{TARGET}" + (f"-{len(extra)}{extra[:1].decode()}" if extra else "") + ".tar.gz"
    (made / f"{name}-{version}-{TARGET}.tar.gz").rename(site.root / file)
    made.rmdir()
    e.update(url=file, format="tar.gz", path=f"{name}/bin/{name}", run=["-config", "{config}", "{module}"])
    e.update(fields)
    return e


def publish(site, *entries, **top):
    (site.root / "registry.json").write_text(json.dumps({"format": 1, "artifacts": list(entries), **top}))


def project(m, name, *registries):
    d = m.base / name
    d.mkdir()
    (d / "tlasm.json").write_text(json.dumps({"tlasm": 1, "registries": [r.url for r in registries]}))
    (d / "Spec.tla").write_text("---- MODULE Spec ----\n====\n")
    return d


def wipe(m):
    shutil.rmtree(m.home / "backends", ignore_errors=True)


def secret_free(m, out):
    check(PASSWORD not in out and AUTH.split()[1] not in out, "the password was printed:\n" + out)
    for p in m.base.rglob("*"):
        if p.name in ("tlasm.json", "tlasm.lock", "installed.json"):
            check(PASSWORD not in p.read_text(), f"the password is in {p}")


def installed_from(m, name):
    return [json.loads(p.read_text()) for p in m.home.glob(f"backends/{name}/*/installed.json")]


def static_site(m, sites):
    """A static site: the first registry that lists the checker wins, one that
    cannot be read stops an unpinned install, and the listed bytes are had."""
    a, b = sites("a", tls=True), sites("b", tls=True)
    publish(a, entry(a, "tlc", "1.0.0"))
    publish(b, entry(b, "tlc", "1.0.0", extra=b"b"), entry(b, "tlc-rs", "0.4.0"))
    d = project(m, "static", a, b)
    path, _ = m.ran("-backend", "tlc", "Spec", cwd=d)
    check(path.endswith("tlc/bin/tlc") and installed_from(m, "tlc")[0]["registry"] == a.url, path)
    check(not b.log, "the second registry was asked for what the first lists")
    m.run("-backend", "tlc-rs", "Spec", cwd=d)
    wipe(m)
    d2 = project(m, "down", sites("down", tls=True, down=True), b)
    m.run("-backend", "tlc", "Spec", cwd=d2, status=255, says=["cannot read the registry", "nothing installed"])
    check(not installed_from(m, "tlc"), "installed past an unreachable registry")
    # other bytes than listed
    evil = sites("evil", tls=True)
    e = entry(evil, "tlc", "1.0.0")
    publish(evil, dict(e, sha256="0" * 64))
    m.run("-backend-install", "tlc", "-backend-registry", evil.url, cwd=d, status=255, says=["not the listed"])
    check(not installed_from(m, "tlc"), "installed bytes that were not listed")
    # the flag replaces the environment's, which replaces the project's
    m.run("-backend-install", "tlc", cwd=d, MANYAN_BACKENDS_REGISTRY=b.url)
    check(installed_from(m, "tlc")[0]["registry"] == b.url, "the environment's")
    wipe(m)
    m.run("-backend-install", "tlc", "-backend-registry", a.url, cwd=d, MANYAN_BACKENDS_REGISTRY=b.url)
    check(installed_from(m, "tlc")[0]["registry"] == a.url, "the flag's")
    wipe(m)


def exits_zero(m, sites):
    """A build whose entry has violation_exit_code 0 is said to be one, when it
    is installed, run or pinned; another is not."""
    a = sites("z")
    publish(a, entry(a, "tlc", "1.5.7", violation_exit_code=0), entry(a, "tlc", "1.8.0"))
    d = project(m, "zero", a)
    said = "tlc 1.5.7 exits 0 even on a violation"
    for args in (["-backend", "tlc@1.5.7", "Spec"], ["-backend", "tlc@1.5.7", "Spec"],
                 ["-backend-install", "tlc@1.5.7"], ["-backend-pin", "tlc@1.5.7"]):   # fresh, then installed
        out = m.run(*args, cwd=d)
        check(out.count(said) == 1, f"{args}: {out}")
    for args in (["-backend", "tlc@1.8.0", "Spec"], ["-backend-install", "tlc@1.8.0"]):
        out = m.run(*args, cwd=d)
        check("exits 0" not in out, f"{args}: {out}")


def sync_pins(m, sites):
    """-sync installs the pinned backends by their hashes, -locked and -frozen
    those tlasm.lock records, and a failed one changes no file
    (specs/sync-pinned-backends)."""
    a = sites("s")
    e, other = entry(a, "tlc", "1.0.0"), entry(a, "tlc", "1.0.0", extra=b"o")
    publish(a, e)
    d = project(m, "sync", a)
    manifest = json.loads((d / "tlasm.json").read_text())
    lockfile = d / "tlasm.lock"

    def pin(backends):
        (d / "tlasm.json").write_text(json.dumps(dict(manifest, **({"backends": backends} if backends else {}))))

    def locked():
        return json.loads(lockfile.read_text())

    def installed():
        return installed_from(m, "tlc")

    # a lock made with no pin reads under -locked as before, saying so
    pin({})
    m.run("-sync", cwd=d)
    old = lockfile.read_bytes()
    wanted = {"version": "1.0.0", "sha256": {TARGET: e["sha256"], "other-system": "0" * 64}}
    pin({"tlc": wanted})
    m.run("-sync", "-locked", cwd=d, says=["does not record the pin of tlc"])
    check(lockfile.read_bytes() == old and not installed(), "-locked without a recorded pin installed or wrote")

    # a registry that serves other bytes: nothing installed, the lock as it was
    built = (a.root / e["url"]).read_bytes()
    (a.root / e["url"]).write_bytes(b"other bytes")
    m.run("-sync", cwd=d, status=255)
    check(lockfile.read_bytes() == old and not installed(), "a failed -sync changed something")
    (a.root / e["url"]).write_bytes(built)

    # -sync installs it and records every system's hash; -lock alone installs none
    m.run("-lock", cwd=d)
    check(locked()["backends"]["tlc"]["sha256"] == wanted["sha256"] and not installed(), locked())
    lockfile.write_bytes(old)
    m.run("-sync", cwd=d)
    check(installed()[0]["sha256"] == e["sha256"], installed())
    one = locked()["backends"]["tlc"]
    check(one == {"version": "1.0.0", "registry": a.url, "sha256": wanted["sha256"]}, one)

    # installed: nothing is asked of the registry, and no file changes
    now, a.log[:] = lockfile.read_bytes(), []
    for flags in ([], ["-locked"], ["-frozen"]):
        m.run("-sync", *flags, cwd=d)
    check(lockfile.read_bytes() == now and not a.log, a.log)

    # a fresh machine, from the lock alone; the manifest's pin differing fails -locked
    wipe(m)
    pin({"tlc": {"version": "1.0.0", "sha256": {TARGET: other["sha256"]}}})
    m.run("-sync", "-locked", cwd=d, status=255, says=["out of date"])
    m.run("-sync", "-frozen", cwd=d)
    check(installed()[0]["sha256"] == e["sha256"], installed())

    # another build under the name is refused, not taken for the pinned one
    publish(a, other)
    m.run("-sync", cwd=d, status=255, says=["not the pin's"])
    check(lockfile.read_bytes() == now, "a failed -sync rewrote the lock")
    publish(a, e)

    # a pin with no hash here installs nothing: said by -sync, a failure of the rest
    wipe(m)
    pin({"tlc": {"version": "1.0.0", "sha256": {"other-system": "0" * 64}}})
    m.run("-sync", cwd=d, says=["has no sha256 for"])
    check(not installed() and locked()["backends"]["tlc"]["sha256"] == {"other-system": "0" * 64}, locked())
    for flags in (["-locked"], ["-frozen"]):
        m.run("-sync", *flags, cwd=d, status=255, says=["has no sha256 for"])

    # a pin removed leaves the lock
    pin({})
    m.run("-sync", cwd=d)
    check("backends" not in locked(), locked())


def sync_0_39_lock(m, sites):
    """-sync installs from a tlasm.lock as 0.39.0's -backend-pin wrote it, with
    no version of a pin."""
    a = sites("o")
    e, rs = entry(a, "tlc", "1.0.0"), entry(a, "tlc-rs", "0.4.0")
    publish(a, e, rs)
    d = project(m, "old", a)
    manifest = json.loads((d / "tlasm.json").read_text())
    lockfile = d / "tlasm.lock"
    written = ('{\n  "tlasm": 1,\n  "requires": {},\n  "packages": {},\n  "backends": {\n    "tlc": {\n'
               f'      "registry": "{a.url}",\n      "sha256": {{\n        "{TARGET}": "{e["sha256"]}"\n'
               '      }\n    }\n  }\n}\n').encode()

    def pin(**backends):
        (d / "tlasm.json").write_text(json.dumps(dict(manifest, backends={
            k.replace("_", "-"): {"version": v["version"], "sha256": {TARGET: v["sha256"]}} for k, v in backends.items()})))

    for flags in ([], ["-locked"], ["-frozen"]):
        wipe(m)
        pin(tlc=e)
        lockfile.write_bytes(written)
        m.run("-sync", *flags, cwd=d)
        check(installed_from(m, "tlc")[0]["sha256"] == e["sha256"], (flags, installed_from(m, "tlc")))
        check(lockfile.read_bytes() == written, (flags, lockfile.read_bytes()))
    # a pin made before the lock recorded it, or with no entry there since
    wipe(m)
    pin(tlc=e, tlc_rs=rs)
    m.run("-sync", "-locked", cwd=d, says=["does not record the pin of tlc-rs"])
    check(installed_from(m, "tlc") and not installed_from(m, "tlc-rs") and lockfile.read_bytes() == written, "-locked")
    m.run("-sync", cwd=d)
    lock = json.loads(lockfile.read_text())["backends"]
    check(installed_from(m, "tlc-rs") and lock["tlc"]["version"] == "1.0.0" and lock["tlc-rs"]["version"] == "0.4.0", lock)
    # 0.39.0's -backend-pin over that lock: its entry beside the newer ones
    mixed = json.loads(lockfile.read_text())
    del mixed["backends"]["tlc"]["version"]
    lockfile.write_text(json.dumps(mixed))
    for flags in (["-frozen"], ["-locked"], []):
        m.run("-sync", *flags, cwd=d)
    check(installed_from(m, "tlc") and installed_from(m, "tlc-rs"), "a lock of both")
    # a pin changed since the lock was written
    wipe(m)
    pin(tlc=entry(a, "tlc", "1.0.0", extra=b"n"))
    lockfile.write_bytes(written)
    m.run("-sync", "-locked", cwd=d, status=255, says=["out of date"])
    m.run("-sync", "-frozen", cwd=d, status=255, says=["has no version"])
    check(not installed_from(m, "tlc") and lockfile.read_bytes() == written, "a changed pin")


def pin_and_lock(m, sites):
    """A pin is a digest, the lock names where to look first, a registry that
    serves other bytes is passed over, and only with an override's registries."""
    a, b = sites("la", tls=True), sites("lb", tls=True)
    e = entry(a, "tlc", "1.0.0")
    shutil.copy(a.root / e["url"], b.root / e["url"])
    publish(a, e)
    publish(b, e)
    d = project(m, "lock", a)
    m.run("-backend-pin", "tlc@1.0.0", cwd=d)
    lock = json.loads((d / "tlasm.lock").read_text())
    check(lock["backends"]["tlc"]["registry"] == a.url and lock["packages"] == {}, lock)
    check(lock["backends"]["tlc"]["sha256"][TARGET] == e["sha256"], lock)
    (d / "tlasm.json").write_text(json.dumps(dict(json.loads((d / "tlasm.json").read_text()), registries=[b.url, a.url])))
    wipe(m)
    b.log.clear()
    m.run("-backend", "tlc", "Spec", cwd=d)
    check(not b.log, "the lock's registry was not asked first")
    # an older release (MANYAN_OLD) reads a lock with "backends" as any other,
    # written by a pin or beside a package's
    old = os.environ.get("MANYAN_OLD")

    def older(*args):
        if not old:
            return
        p = subprocess.run([old, *args], cwd=d, env=m.env, capture_output=True, text=True, timeout=120)
        check(p.returncode == 0, f"the older release refused {args}:\n{p.stdout}{p.stderr}")
        print(f"     older release, {' '.join(args)}: {p.stdout.strip()}")

    older("-sync", "-frozen")
    older("-sync")
    check(json.loads((d / "tlasm.lock").read_text()) == lock, "the older release rewrote a current lock")
    # -lock and -sync keep the key
    (d / "dep").mkdir()
    (d / "dep" / "Dep.tla").write_text("---- MODULE Dep ----\n====\n")
    (d / "dep" / "tlasm.json").write_text('{"tlasm": 1, "name": "dep", "modules": ["Dep.tla"]}')
    manifest = json.loads((d / "tlasm.json").read_text())
    (d / "tlasm.json").write_text(json.dumps(dict(manifest, tlasm=2, workspace={"members": ["dep"]}, dependencies={"dep": {"path": "dep"}})))
    for verb in ("-lock", "-sync"):
        m.run(verb, cwd=d)
        check(json.loads((d / "tlasm.lock").read_text())["backends"] == lock["backends"], f"{verb} dropped backends")
    older("-sync", "-frozen")
    older("-sync")
    # the lock's registry serving other bytes: the next one has the pin's
    wipe(m)
    (a.root / e["url"]).write_bytes(b"other")
    m.run("-backend", "tlc", "Spec", cwd=d, says=["not the listed"])
    check(installed_from(m, "tlc")[0]["registry"] == b.url, "passed over")
    # an override is all there is: the lock's registry is not used around it
    wipe(m)
    m.run("-backend-install", "tlc", "-backend-registry", a.url, cwd=d, status=255)
    # a later listing does not change what the pin gives
    publish(b, e, entry(b, "tlc", "1.0.0", extra=b"new"))
    wipe(m)
    m.run("-backend", "tlc", "Spec", cwd=d, says=["not the listed"])
    check(installed_from(m, "tlc")[0]["sha256"] == e["sha256"], "the pin's build")
    wipe(m)
    m.run("-backend", "tlc", "Spec", cwd=d, status=255, says=["pinned SHA-256"],
          MANYAN_BACKENDS_REGISTRY=a.url)
    wipe(m)
    m.run("-backend-install", "tlc", cwd=d, says=["not the listed"])
    check(installed_from(m, "tlc")[0]["sha256"] == e["sha256"], "-backend-install takes the pin's build")
    wipe(m)


def pin_from_cache(m, sites):
    """A build installed from one registry is not pinned in a project of another."""
    a, b = sites("ca", tls=True), sites("cb", tls=True)
    ea, eb = entry(a, "tlc", "1.0.0"), entry(b, "tlc", "1.0.0", extra=b"b")
    publish(a, ea)
    publish(b, eb)
    da, db = project(m, "from-a", a), project(m, "from-b", b)
    m.run("-backend-install", "tlc", cwd=da)
    m.run("-backend-pin", "tlc@1.0.0", cwd=db)
    pin = json.loads((db / "tlasm.json").read_text())["backends"]["tlc"]
    check(pin["sha256"][TARGET] == eb["sha256"] and "release" not in pin, pin)
    check(json.loads((db / "tlasm.lock").read_text())["backends"]["tlc"]["registry"] == b.url, "the lock's registry")
    p = subprocess.run([m.manyan, "-backend", "tlc", "Spec"], cwd=db, env=m.env, capture_output=True, text=True)
    check(p.returncode == 0 and "pin has no" not in p.stderr, p.stderr)
    # a project that names no registry does not pin another's build
    d = m.base / "no-registry"
    d.mkdir()
    m.index(archive(m.base, "tlc", "9.0.0"))
    m.run("-backend-pin", "tlc@1.0.0", cwd=d, status=255, says=["does not name"])
    # asked again, A's build replaces B's; a run pinned to B's does not use it
    m.run("-backend-install", "tlc", cwd=da)
    m.run("-backend", "tlc", "Spec", cwd=db, status=255, says=["not the pin's"])
    # a pin that cannot record its registry names the commands that do
    dn = project(m, "no-lock", a)
    manifest = json.loads((dn / "tlasm.json").read_text())
    (dn / "tlasm.json").write_text(json.dumps(dict(manifest, dependencies={"dep": {"path": "dep"}})))
    m.run("-backend-pin", "tlc@1.0.0", cwd=dn, says=["`manyan -lock`", "`manyan -backend-pin tlc@1.0.0`"])
    check(not (dn / "tlasm.lock").exists(), "a pin made a lock of no packages")
    check([i["sha256"] for i in installed_from(m, "tlc")] == [ea["sha256"]], installed_from(m, "tlc"))
    wipe(m)


def credentials(m, sites):
    """A password goes to the registry's own host over https, never to one a
    redirect or an entry's URL names, and is never printed."""
    cdn = sites("cdn", tls=True, host="localhost")
    gh = sites("gh", tls=True, auth=True, redirect=cdn)
    e = entry(gh, "tlc", "1.0.0")
    shutil.copy(gh.root / e["url"], cdn.root / e["url"])
    publish(gh, e)
    d = project(m, "private", gh)
    out = m.run("-backend-install", "tlc", cwd=d, status=255, says=["cannot read the registry"])
    home = m.base / "userhome"
    home.mkdir()
    (home / ".netrc").write_text(f"machine localhost login ann password {PASSWORD}\n")
    out = m.run("-backend-install", "tlc", cwd=d, HOME=str(home), status=255)
    check(all(auth is None for _, auth in gh.log), "another host's netrc entry went to the registry")
    out = m.run("-backend-install", "tlc", cwd=d, HOME=str(home), **{gh.env(): f"ann:{PASSWORD}"})
    check(gh.log[-1][1] == AUTH, "the registry did not get the password")
    check(cdn.log and all(auth is None for _, auth in cdn.log), f"a redirect took the password: {cdn.log}")
    secret_free(m, out)
    wipe(m)
    out = m.run("-backend-install", "tlc", cwd=d, status=255, **{gh.env(): f"ann:wrong-{PASSWORD}"})
    secret_free(m, out)
    # an entry's URL on another host
    publish(gh, dict(e, url=cdn.url + e["url"]))
    cdn.log.clear()
    m.run("-backend-install", "tlc", cwd=d, **{gh.env(): f"ann:{PASSWORD}"})
    check(cdn.log and all(auth is None for _, auth in cdn.log), f"an entry's URL took the password: {cdn.log}")
    wipe(m)
    # ~/.netrc, then the user's own file, which others may not read
    publish(gh, e)
    (home / ".netrc").write_text(f"machine 127.0.0.1\nlogin ann\npassword {PASSWORD}\n")
    m.run("-backend-install", "tlc", cwd=d, HOME=str(home))
    wipe(m)
    (home / ".netrc").unlink()
    auth = home / ".config" / "manyan" / "backends-auth"
    auth.parent.mkdir(parents=True)
    auth.write_text(f"machine 127.0.0.1 login ann password {PASSWORD}\n")
    auth.chmod(0o644)
    env = {"HOME": str(home), "XDG_CONFIG_HOME": ""}
    out = m.run("-backend-install", "tlc", cwd=d, status=255, says=[str(auth), "chmod 600"], **env)
    secret_free(m, out)
    auth.chmod(0o600)
    m.run("-backend-install", "tlc", cwd=d, **env)
    wipe(m)
    # http: nothing secret without the flag, and fine with no password
    plain = sites("plain", auth=True)
    publish(plain, entry(plain, "tlc", "1.0.0"))
    d = project(m, "http", plain)
    out = m.run("-backend-install", "tlc", cwd=d, status=255, says=["https://"], **{plain.env(): f"ann:{PASSWORD}"})
    check(not plain.log, "asked over http with a password at hand")
    secret_free(m, out)
    m.run("-backend-install", "tlc", "-backend-insecure", cwd=d, **{plain.env(): f"ann:{PASSWORD}"})
    wipe(m)
    plain.auth = False
    m.run("-backend-install", "tlc", cwd=d)
    wipe(m)
    out = m.run("-backend-install", "tlc", "-backend-registry", f"https://ann:{PASSWORD}@127.0.0.1:1/", status=255)
    secret_free(m, out)


def entries(m, sites):
    """The formats, what an entry requires, and what is skipped (#1927)."""
    a = sites("fmt", tls=True)
    bins = m.base / "bin"
    bins.mkdir()

    def program(name, text):
        (bins / name).write_text("#!/bin/sh\n" + text)
        (bins / name).chmod(0o755)

    path = f"{bins}:{os.environ['PATH']}"
    (a.root / "one").write_text(FAKE)
    one = {"checker": "one", "version": "1", "target": TARGET, "url": "one", "format": "binary", "path": "",
           "sha256": hashlib.sha256(FAKE.encode()).hexdigest(), "run": ["{module}"]}
    (a.root / "tool.jar").write_text("jar")
    jar = {"checker": "jarred", "version": "1", "target": "any", "url": "tool.jar", "format": "file", "path": "",
           "sha256": hashlib.sha256(b"jar").hexdigest(), "requires": ["fakejava"],
           "run": ["fakejava", "-cp", "{file}", "Main", "-config", "{config}", "{module}"]}
    foreign = entry(a, "tlc", "1.0.0", path="top/tlc", checker="odd")
    import tarfile
    import io
    with tarfile.open(a.root / "odd.tar.gz", "w:gz") as t:
        for member, data in (("top/tlc", FAKE.encode()), ("LICENSE", b"l")):
            info = tarfile.TarInfo(member)
            info.size, info.mode = len(data), 0o755
            t.addfile(info, io.BytesIO(data))
    foreign.update(url="odd.tar.gz", sha256=hashlib.sha256((a.root / "odd.tar.gz").read_bytes()).hexdigest())
    good = entry(a, "g", "1")
    publish(a, one, jar, foreign, good, dict(good, format="zip"), dict(good, target="plan9-mips"),
            dict(good, checker="only-zip", format="zip"))
    reg = ["-backend-registry", a.url]
    checker = Path(__file__).parent / "backend-registry-conformance" / "run.sh"
    conforms = lambda: subprocess.run([checker, a.url], env=m.env, capture_output=True, text=True, timeout=300)
    p = conforms()
    check(p.returncode == 0, "the test registry does not conform:\n" + p.stdout + p.stderr)
    m.run("-backend", "one", "Spec", *reg)
    m.run("-backend", "odd", "Spec", *reg)
    m.run("-backend", "g", "Spec", *reg)
    m.run("-backend-install", "only-zip", *reg, status=255, says=["no registry lists only-zip"])
    a.log.clear()
    m.run("-backend", "jarred", "Spec", *reg, status=255, says=["jarred 1 needs fakejava, which is not on the PATH"])
    check([p for p, _ in a.log] == ["/registry.json"], f"downloaded before the check: {a.log}")
    program("fakejava", 'printf "%s\\n" "$0" "$@" > "$FAKE_LOG"\n')
    (m.base / "Spec.cfg").write_text("")
    m.run("-backend", "jarred", "Spec", *reg, PATH=path)
    _, got = m.argv()
    check(got[0] == "-cp" and got[1].endswith("/jarred/tool.jar") and got[2:] == ["Main", "-config", "Spec.cfg", "Spec"], got)
    wipe(m)
    if TARGET.startswith("linux"):
        program("getconf", 'echo "glibc 2.35"\n')
        new = entry(a, "g", "1", extra=b"new", glibc="2.39")
        publish(a, good, new)
        m.run("-backend", "g", "Spec", *reg, PATH=path)
        check(installed_from(m, "g")[0]["sha256"] == good["sha256"], "the build this glibc runs")
        wipe(m)
        publish(a, new)
        a.log.clear()
        m.run("-backend", "g", "Spec", *reg, PATH=path, status=255, says=["g 1 needs glibc 2.39; this system has 2.35"])
        check([p for p, _ in a.log] == ["/registry.json"] and not installed_from(m, "g"), a.log)
        program("getconf", "exit 1\n")
        m.run("-backend", "g", "Spec", *reg, PATH=path, status=255, says=["is not glibc"])
        program("getconf", 'echo "glibc 2.100"\n')
        m.run("-backend", "g", "Spec", *reg, PATH=path)
        wipe(m)
    # TLC itself as a file: our options translated, the run's module and config left to them
    java = dict(jar, checker="tlc", run=["java", "-cp", "{file}", "tlc2.TLC", "-config", "{config}", "{module}"],
                requires=["java"], url="tla2tools.jar")
    (a.root / "tla2tools.jar").write_text("jar")
    publish(a, java)
    program("java", 'printf "%s\\n" "$0" "$@" > "$FAKE_LOG"\n')
    m.run("-backend", "tlc", "-config", "Spec.cfg", "-workers", "2", "Spec", *reg, PATH=path)
    _, got = m.argv()
    check(got[0] == "-cp" and got[1].endswith("/tlc/tla2tools.jar") and got[2:7] == ["tlc2.TLC", "-config", "Spec.cfg", "-workers", "2"]
          and got[7] == "-metadir" and got[9:] == ["Spec"], got)
    lib = m.base / "with-modules"
    (lib / "tlasm_modules" / "dep").mkdir(parents=True)
    (lib / "tlasm_modules" / "dep" / "Dep.tla").write_text("---- MODULE Dep ----\n====\n")
    (lib / "tlasm.json").write_text('{"tlasm": 1}')
    (lib / "Spec.tla").write_text("---- MODULE Spec ----\n====\n")
    m.run("-backend", "tlc", "Spec", *reg, PATH=path, cwd=lib)
    _, got = m.argv()
    check(got[0].startswith("-DTLA-Library=") and got[1] == "-cp" and got[3] == "tlc2.TLC" and "-config" not in got, got)
    wipe(m)
    # bare names, and the file's format
    v1, v2 = entry(a, "g", "1"), entry(a, "g", "2")
    publish(a, v1, v2)
    m.run("-backend", "g", "Spec", *reg, status=255, says=["several versions", "g@1", "g@2"])
    publish(a, v1, v2, latest={"g": "1"})
    m.run("-backend", "g", "Spec", *reg)
    check(installed_from(m, "g")[0]["version"] == "1", "latest's")
    wipe(m)
    out = m.run("-backend-list", "-all", *reg)
    check(out.split("\n")[:2] == ["g 2", "g 1"], out)
    for bad in (2, 0, 1.5, "1", None):
        (a.root / "registry.json").write_text(json.dumps({"format": bad, "artifacts": [v1]}))
        m.run("-backend-install", "g", *reg, status=255, says=["nothing installed"])


def as_before_safec(m, sites):
    """What typing the registry code for safe-c (#1603) must not change: the
    order of -backend-list -all among versions that compare equal, versions
    whose digits run past 2^63, and a glibc asked of getconf's stdout alone."""
    a = sites("z")
    reg = ["-backend-registry", a.url]

    def listed(*versions):
        publish(a, *(entry(a, "g", v) for v in versions))
        return m.run("-backend-list", "-all", *reg).split("\n")[:len(versions)]

    got = listed("1.1", "1.01", "2", "1.001")
    check(got == ["g 2", "g 1.1", "g 1.01", "g 1.001"], f"equal versions, not in the registry's order: {got}")
    got = listed("1.001", "1.01", "2", "1.1")
    check(got == ["g 2", "g 1.001", "g 1.01", "g 1.1"], f"equal versions, not in the registry's order: {got}")
    big = ["9300000000000000000", "9400000000000000000", "18000000000000000000"]
    got = listed(*big)
    check(got == [f"g {v}" for v in reversed(big)], f"versions past 2^63: {got}")
    if TARGET.startswith("linux"):
        wipe(m)
        bin = m.base / "noisy"
        bin.mkdir()
        (bin / "getconf").write_text('#!/bin/sh\necho "getconf: a warning" >&2\necho "glibc 2.39"\n')
        (bin / "getconf").chmod(0o755)
        publish(a, entry(a, "g", "1", glibc="2.39"))
        out = m.run("-backend-install", "g", *reg, PATH=f"{bin}:{os.environ['PATH']}")
        check(installed_from(m, "g") and "a warning" not in out, out)
    wipe(m)


def trace(m, sites):
    """Installs over random registries, pins and locks, each the one
    specs/backend-registry allows: Listed, Verified, FirstWins, SkipDown
    never, LockFirst."""
    rng = random.Random(1898)
    regs = [sites("t1"), sites("t2")]
    builds = [entry(regs[0], "tlc", "1.0.0", extra=b) for b in (b"one", b"two")]
    files = [(regs[0].root / e["url"]).read_bytes() for e in builds]
    d = project(m, "trace", *regs)
    closed = "http://127.0.0.1:1/"
    seen = set()
    for step in range(60):
        listing = [sorted(rng.sample([0, 1], rng.choice([0, 1, 1, 2]))) for _ in regs]
        up = [rng.random() < 0.8 for _ in regs]
        evil = [rng.random() < 0.2 for _ in regs]
        pin = rng.choice([None, 0, 1])
        lock = rng.choice([None, 0, 1])
        order = rng.choice([(0, 1), (1, 0)])
        for r, site in enumerate(regs):
            for b, e in enumerate(builds):
                (site.root / e["url"]).write_bytes(b"other" if evil[r] else files[b])
            publish(site, *[builds[b] for b in listing[r]])
        url = lambda r: regs[r].url if up[r] else closed
        manifest = {"tlasm": 1, "registries": [url(r) for r in order]}
        if pin is not None:
            manifest["backends"] = {"tlc": {"version": "1.0.0", "sha256": {TARGET: builds[pin]["sha256"]}}}
        (d / "tlasm.json").write_text(json.dumps(manifest))
        (d / "tlasm.lock").unlink(missing_ok=True)
        if lock is not None:
            (d / "tlasm.lock").write_text(json.dumps({"tlasm": 1, "backends": {"tlc": {"registry": url(lock)}}}))
        wipe(m)
        # what the spec's Install allows: the registry and the build, or none
        want = None
        if pin is not None:
            first = [lock] if lock is not None else []
            for r in first + [r for r in order if r != lock]:
                if up[r] and pin in listing[r] and not evil[r]:
                    want = url(r), builds[pin]["sha256"]
                    break
        else:
            for r in order:
                if not up[r]:
                    break
                if listing[r]:
                    want = None if evil[r] else (url(r), builds[listing[r][-1]]["sha256"])
                    break
        args = ["-backend", "tlc", "Spec"] if pin is not None and step % 2 else ["-backend-install", "tlc"]
        what = f"step {step}: listing {listing}, up {up}, evil {evil}, pin {pin}, lock {lock}, order {order}"
        p = subprocess.run([m.manyan, *args], cwd=d, env=m.env, capture_output=True, text=True, timeout=120)
        got = [(i["registry"], i["sha256"]) for i in installed_from(m, "tlc")]
        check(got == ([want] if want else []) and p.returncode == (0 if want else 255),
              f"{what}: wanted {want}, got {got}, exit {p.returncode}:\n{p.stdout}{p.stderr}")
        seen.add((pin is None, want is None))
    check(len(seen) == 4, f"the trace never reached {seen}")


def default_upstream(m, sites):
    """The default registry without "latest" asks the same of an upstream's build."""
    if not TARGET.startswith("linux"):
        return
    bins = m.base / "bin"
    bins.mkdir()
    (bins / "getconf").write_text('#!/bin/sh\necho "glibc 2.35"\n')
    (bins / "getconf").chmod(0o755)
    path = f"{bins}:{os.environ['PATH']}"
    m.index(archive(m.base, "tlc", "9.0.0"))
    (m.base / "rs").write_text(FAKE)
    e = {"checker": "tlc-rs", "version": "0.4.0", "target": TARGET, "url": f"file://{m.base}/rs", "format": "binary", "path": "",
         "sha256": hashlib.sha256(FAKE.encode()).hexdigest(), "run": [], "glibc": "2.39"}
    (m.base / "registry.json").write_text(json.dumps({"format": 1, "artifacts": [e]}))
    m.run("-backend-install", "tlc-rs@0.4.0", PATH=path, status=255, says=["tlc-rs 0.4.0 needs glibc 2.39; this system has 2.35"])
    check(not installed_from(m, "tlc-rs"), "installed a build the system cannot run")
    (m.base / "registry.json").write_text(json.dumps({"format": 1, "artifacts": [dict(e, glibc="2.34", requires=["no-such-prog"])]}))
    m.run("-backend-install", "tlc-rs@0.4.0", PATH=path, status=255, says=["needs no-such-prog"])
    (m.base / "registry.json").write_text(json.dumps({"format": 1, "artifacts": [dict(e, glibc="2.34")]}))
    m.run("-backend-install", "tlc-rs@0.4.0", PATH=path)
    wipe(m)


def default_registry(m, sites):
    """The default registry: with no "latest" as before (the index's build,
    then ours); with it, as the contract: the last listed."""
    first, last = archive(m.base, "tlc", "1.0.0"), archive(m.base, "tlc", "1.0.0", extra=b"later")
    shutil.copy(m.base / f"tlc-1.0.0-{TARGET}.tar.gz", m.base / "last.tar.gz")
    last.update(url=f"file://{m.base}/last.tar.gz")
    first = archive(m.base, "tlc", "1.0.0")
    m.index(first)
    listed = [dict(e, format="tar.gz", path="tlc/bin/tlc", run=[]) for e in (first, last)]
    (m.base / "registry.json").write_text(json.dumps({"format": 1, "artifacts": listed}))
    m.run("-backend-install", "tlc")
    check(installed_from(m, "tlc")[0]["sha256"] == first["sha256"], "without latest: the index's build")
    wipe(m)
    (m.base / "registry.json").write_text(json.dumps({"format": 1, "latest": {"tlc": "1.0.0"}, "artifacts": listed}))
    m.run("-backend-install", "tlc")
    check(installed_from(m, "tlc")[0]["sha256"] == last["sha256"], "with latest: the last listed")
    wipe(m)


def untrusted(manyan, base, cert):
    """Whether manyan refuses the test's certificate, as a CLI_DEPS build on
    macOS does, which asks only the keychain."""
    site = Site(base, "127.0.0.1", cert)
    publish(site)
    env = dict(os.environ, HOME=str(base), MANYAN_HOME=str(base / "home"), CURL_CA_BUNDLE=str(cert[0]),
               SSL_CERT_FILE=str(cert[0]), NO_PROXY="*", no_proxy="*")
    p = subprocess.run([manyan, "-backend-list", "-all", "-backend-registry", site.url], env=env, capture_output=True, text=True, timeout=120)
    site.server.shutdown()
    return "SSL peer certificate" in p.stderr


def main():
    manyan = str(Path(sys.argv[1]).resolve())
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        given = os.environ.get("BACKEND_REGISTRY_CERT")
        cert, key = (Path(given) if given else tmp) / "cert.pem", (Path(given) if given else tmp) / "key.pem"
        if not given:
            subprocess.run(["openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "2", "-keyout", key,
                            "-out", cert, "-subj", "/CN=localhost", "-addext", "subjectAltName=DNS:localhost,IP:127.0.0.1"],
                           check=True, capture_output=True)
        no_https = sys.platform == "darwin" and untrusted(manyan, tmp / "probe", (cert, key))
        check(not (no_https and given), "the certificate of BACKEND_REGISTRY_CERT is not trusted")
        for case in (static_site, exits_zero, sync_pins, sync_0_39_lock, as_before_safec, pin_from_cache, default_upstream, pin_and_lock, credentials, entries, default_registry, trace):
            if no_https and case not in (exits_zero, sync_pins, sync_0_39_lock, as_before_safec, default_upstream, default_registry, trace):
                print(f"skip {case.__name__}: this build trusts only the keychain's certificates")
                continue
            base = tmp / case.__name__
            base.mkdir()
            m = Manyan(manyan, base)
            m.env.update(CURL_CA_BUNDLE=str(cert), SSL_CERT_FILE=str(cert), HOME=str(base), NO_PROXY="*", no_proxy="*")
            m.env.pop("MANYAN_BACKENDS_REGISTRY", None)

            def sites(name, tls=False, host="127.0.0.1", auth=False, redirect=None, down=False):
                s = Site(base / "sites" / name, host, (cert, key) if tls else None, auth, redirect)
                if down:
                    s.server.shutdown()
                    s.server.server_close()
                return s

            case(m, sites)
            check(not m.leftovers(), f"{case.__name__} left {m.leftovers()}")
            print(f"ok   {case.__name__}")
    print("backend_registry.py: passed")


if __name__ == "__main__":
    main()
