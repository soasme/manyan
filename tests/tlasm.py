"""The TLA+ spec manager, manyan -add, -remove, -lock and -sync (docs/tlasm.md),
on git repositories made here and reached by file://.

usage: tlasm.py MANYAN [--impl c|python|js|rust] [--only TEST] [--community DIR] [--net] [--sshd]

The conformance suite of docs/tlasm.md. With --impl, the tlasm commands
(-add, -remove, -lock, -sync) go to that implementation's shim; specs are
still checked, and -test run, by MANYAN. A shim is run with git, curl and tar
failing on PATH, and each tlasm.lock it writes must be, byte for byte, the
one MANYAN writes for the same project.

With --community, also CommunityModules, from the module files in DIR.
With --net, also CommunityModules from GitHub at its tag NET_TAG: the one
test that needs the network, so not part of `make test`.
With --sshd, also an sshd started on 127.0.0.1, skipped where there is none.
"""
import argparse
import fcntl
import getpass
import hashlib
import gzip
import json
import os
import re
import resource
import shutil
import signal
import socket
import subprocess
import tarfile
import sys
import tempfile
import time
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "specs/tlasm"))
import tlasm_trace   # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
NET_TAG = "202611060952"
ENV = dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
           GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@example.org",
           GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@example.org")


COMMANDS = ("-add", "-remove", "-lock", "-sync")
# the shim of each implementation, and what its environment has besides ENV
SHIMS = {"python": ([sys.executable, "-m", "manyan.tlasm"], {"PYTHONPATH": str(ROOT / "python")}),
         "js": (["node", str(ROOT / "javascript" / "tlasm-cli.js")], {}),
         "rust": ([str(ROOT / "crates" / "target" / "debug" / "examples" / "tlasm")], {})}
SHIM = None   # (command, environment) of --impl, None for MANYAN itself


def use_shim(impl, tmp):
    """The shim of impl, with a PATH on which git, curl and tar fail."""
    global SHIM
    command, extra = SHIMS[impl]
    check(shutil.which(command[0]), f"--impl {impl}: there is no {command[0]}")
    stubs = tmp / "stubs"
    stubs.mkdir()
    for name in ("git", "curl", "tar"):
        (stubs / name).write_text(f"#!/bin/sh\necho 'tlasm.py: {name} was run' >&2\nexit 99\n")
        (stubs / name).chmod(0o755)
    command = [shutil.which(command[0]), *command[1:]]
    SHIM = command, dict(ENV, **extra, PATH=f"{stubs}{os.pathsep}{ENV['PATH']}")


def check(cond, what):
    if not cond:
        sys.exit(f"tlasm.py: FAILED: {what}")


def module(name, body="", extends="Naturals"):
    return f"---- MODULE {name} ----\nEXTENDS {extends}\n{body}\n====\n"


class Repo:
    """A bare repository, and the clone its commits are made in."""

    def __init__(self, base, name):
        self.work, self.bare = base / "work" / name, base / f"{name}.git"
        self.url = f"file://{self.bare}"
        self.git("init", "-q", "--bare", str(self.bare), cwd=base)
        self.work.mkdir(parents=True)
        self.git("init", "-q")

    def git(self, *args, cwd=None):
        return subprocess.run(["git", *args], cwd=cwd or self.work, env=ENV, check=True,
                              capture_output=True, text=True).stdout.strip()

    def commit(self, files, tag=None, deps=None, annotated=False, **manifest):
        for path, text in files.items():
            (self.work / path).parent.mkdir(parents=True, exist_ok=True)
            (self.work / path).write_text(text)
        if deps is not None or manifest:
            m = {"tlasm": 1, **manifest, **({"dependencies": deps} if deps else {})}
            (self.work / "tlasm.json").write_text(json.dumps(m))
        self.git("add", "-A")
        self.git("commit", "-qm", tag or "c", "--allow-empty")
        if tag:
            self.git("tag", "-f", *(["-a", "-m", tag] if annotated else []), tag)
        self.git("push", "-qf", str(self.bare), "HEAD:refs/heads/main", "--tags")
        return self.git("rev-parse", "HEAD")


def contents(path):
    """path's bytes, or None where there are none to read."""
    try:
        return path.read_bytes()
    except OSError:
        return None


class Project:
    def __init__(self, manyan, base, name, deps=None):
        self.manyan, self.dir = manyan, base / name
        self.dir.mkdir()
        if deps is not None:
            self.manifest(deps)

    def manifest(self, deps):
        (self.dir / "tlasm.json").write_text(json.dumps({"tlasm": 1, "dependencies": deps}))

    def run(self, *args, status=0, says=(), cwd=None, limit=None):
        def cap():   # a file-size limit, whose write fails as a full disk's does
            signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
            resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))
        shim = SHIM if args and args[0] in COMMANDS else None
        command, env = shim or ([self.manyan], ENV)
        lock = self.dir / "tlasm.lock"
        had = contents(lock)
        record = tlasm_trace.recorder(self.dir, args, cwd)
        p = subprocess.run([*command, *args], cwd=cwd or self.dir, env=env, capture_output=True, text=True,
                           preexec_fn=cap if limit else None, timeout=600)
        out = p.stdout + p.stderr
        record(p.returncode)
        check(p.returncode == status, f"{args}: exit {p.returncode}, not {status}:\n{out}")
        for s in says:
            check(s in out, f"{args}: no {s!r} in:\n{out}")
        if shim:
            check("tlasm.py: " not in out, f"{args}: a subprocess:\n{out}")
            if not p.returncode and contents(lock) not in (None, had):
                self.same_lock(args)
        return out

    def same_lock(self, args):
        """The lock just written is the one MANYAN writes."""
        with tempfile.TemporaryDirectory() as tmp:
            copy = Path(tmp) / "p"
            if "workspace" in json.loads((self.dir / "tlasm.json").read_bytes()):   # its members too
                shutil.copytree(self.dir, copy, ignore=shutil.ignore_patterns("tlasm_modules", "tlasm.lock*"))
            else:
                copy.mkdir()
                shutil.copyfile(self.dir / "tlasm.json", copy / "tlasm.json")
            p = subprocess.run([self.manyan, "-lock"], cwd=copy, env=ENV, capture_output=True, text=True, timeout=600)
            check(not p.returncode, f"{args}: manyan cannot lock its tlasm.json:\n{p.stdout}{p.stderr}")
            mine, its = (self.dir / "tlasm.lock").read_text(), (copy / "tlasm.lock").read_text()
            check(mine == its, f"{args}: tlasm.lock is not manyan's:\n{mine}\nmanyan's:\n{its}")

    def fails(self, *args, says, limit=None):
        """args fail saying says, and change nothing."""
        before = self.files()
        self.run(*args, status=255, says=says, limit=limit)
        check(self.files() == before, f"{args} failed but changed the project")

    def files(self):
        return {str(p.relative_to(self.dir)): p.read_bytes() for p in sorted(self.dir.rglob("*")) if p.is_file()}

    def read(self, name):
        return json.loads((self.dir / name).read_text())

    def installed(self):
        return sorted(p.name for p in (self.dir / "tlasm_modules").glob("*.tla"))


def sha(directory, names):
    lines = "".join(f"{hashlib.sha256((directory / n).read_bytes()).hexdigest()}  {n}\n" for n in names)
    return "sha256:" + hashlib.sha256(lines.encode()).hexdigest()


def standard_example(tmp):
    """The hash the standard works out."""
    for n in "AB":
        (tmp / f"{n}.tla").write_text(f"---- MODULE {n} ----\n====\n")
    doc = (ROOT / "docs/tlasm.md").read_text()
    check(sha(tmp, ["A.tla", "B.tla"]) == re.search(r'"hash": "(sha256:\w+)"', doc)[1], "docs/tlasm.md's hash example")
    for block in re.findall(r"```json\n(.*?)```", doc, re.S):   # but the one line of a dependency
        json.loads(block if block.startswith("{") else "{" + block + "}")


def packages(manyan, base):
    base.mkdir()
    util = Repo(base, "util")
    util.commit({"Util.tla": module("Util", "Twice(x) == 2 * x")}, "v1.0.0")
    util.commit({"Util.tla": module("Util", "Twice(x) == x + x")}, "v1.2.0", annotated=True)
    old = util.git("rev-parse", "v1.0.0")
    util.commit({"Util.tla": module("Util", "Twice(x) == x + x + 0")}, "v2.0.0")
    graphs = Repo(base, "graphs")
    graphs.commit({"modules/Graphs.tla": module("Graphs", "Four == Twice(2)", "Naturals, Util"),
                   "other/No.tla": module("No")}, "v0.1.0",
                  deps={"util": {"git": util.url, "version": "^1.0.0"}}, name="graphs")

    # -add takes the highest version tag, ^ for three numbers
    p = Project(manyan, base, "p")
    p.run("-add", util.url + "@v1.0.0", says=["util v1.0.0"])
    check(p.read("tlasm.json")["dependencies"]["util"] == {"git": util.url, "version": "^1.0.0"}, "-add URL@TAG")
    lock = p.read("tlasm.lock")["packages"]["util"]
    check(lock["commit"] == old and lock["tag"] == "v1.0.0" and lock["files"] == ["Util.tla"], lock)
    check(lock["hash"] == sha(p.dir / "tlasm_modules", ["Util.tla"]), "the lock's hash")

    # a transitive dependency; the highest minimum wins
    p.run("-add", graphs.url, says=["graphs v0.1.0"])
    check(p.installed() == ["Graphs.tla", "Util.tla"], p.installed())
    check(p.read("tlasm.lock")["packages"]["util"]["tag"] == "v1.0.0", "a minimum is not the latest")
    p.run("-add", util.url + "@v1.2.0", says=["util v1.2.0"])
    check("x + x }" not in (p.dir / "tlasm_modules/Util.tla").read_text(), "v1.2.0")

    # a check finds the modules, from a directory below the project too,
    # and -DTLA-Library comes first
    spec = p.dir / "specs" / "deep"
    spec.mkdir(parents=True)
    (spec / "S.tla").write_text(module("S", "ASSUME PrintT(Four)", "Naturals, TLC, Graphs"))
    (spec / "S.cfg").write_text("")
    p.run("S", cwd=spec, says=["4\n"])
    p.run(str(spec / "S.tla"), cwd=base, says=["4\n"])
    (p.dir / "mine").mkdir()
    (p.dir / "mine/Graphs.tla").write_text(module("Graphs", "Four == 5"))
    p.run(f"-DTLA-Library={p.dir / 'mine'}", "S", cwd=spec, says=["5\n"])
    bare = base / "bare"
    bare.mkdir()
    shutil.copy(spec / "S.tla", bare)
    shutil.copy(spec / "S.cfg", bare)
    shutil.copytree(p.dir / "tlasm_modules", bare / "tlasm_modules")
    p.run("S", cwd=bare, status=150, says=["Cannot find source file for module Graphs"])

    # a conflict names every requirer; a missing tag and a range none has
    p.fails("-add", util.url + "@v2.0.0", says=["conflicting requirements for util:",
                                               "the project requires version ^2.0.0", "graphs v0.1.0 requires version ^1.0.0"])
    p.fails("-add", util.url + "@v9.9.9", says=["no tag v9.9.9 in"])
    q = Project(manyan, base, "q", {"util": {"git": util.url, "version": ">=3.0.0"}})
    q.fails("-sync", says=["no version tag of", "satisfies >=3.0.0"])
    # a pin must satisfy the ranges
    q.manifest({"graphs": {"git": graphs.url, "tag": "v0.1.0"}, "util": {"git": util.url, "tag": "v2.0.0"}})
    q.fails("-sync", says=["conflicting requirements for util", "the project requires tag v2.0.0"])
    q.manifest({"graphs": {"git": graphs.url, "tag": "v0.1.0"}, "util": {"git": util.url, "commit": old}})
    q.run("-sync")
    check(q.read("tlasm.lock")["packages"]["util"]["commit"] == old, "a commit pin")
    # no range: a pinned commit needs no version tag
    loose = util.commit({"Util.tla": module("Util", "Twice(x) == 2 * x")})
    q.manifest({"util": {"git": util.url, "commit": loose}})
    shutil.rmtree(q.dir / "tlasm_modules")
    q.run("-sync")

    # -remove prunes what only the removed one needed; unknown fields stay
    m = p.read("tlasm.json")
    m["name"], m["x-note"] = "p", ["kept", {"a": 1}]
    m["dependencies"].pop("util")
    (p.dir / "tlasm.json").write_text(json.dumps(m))
    p.run("-sync")
    check(p.installed() == ["Graphs.tla", "Util.tla"], "util is graphs'")
    p.run("-remove", "graphs")
    check(p.installed() == [] and p.read("tlasm.lock")["packages"] == {}, "-remove prunes")
    check(p.read("tlasm.json")["x-note"] == ["kept", {"a": 1}], "unknown fields")
    p.fails("-remove", "graphs", says=["no dependency graphs"])

    # an edit that brings tlasm.json back to the lock's is saved too
    p.run("-add", util.url + "@v1.0.0")
    deps = p.read("tlasm.json")["dependencies"]
    p.manifest({**deps, "bad": {"git": util.url, "version": "9"}})
    p.run("-sync", status=255)
    p.run("-remove", "bad", says=["up to date"])
    check(p.read("tlasm.json")["dependencies"] == deps, "-remove saves tlasm.json")
    p.manifest({})
    p.run("-add", util.url + "@v1.0.0")
    check(p.read("tlasm.json")["dependencies"] == deps, "-add saves tlasm.json")

    # two packages that give one module name both
    nets = Repo(base, "nets")
    nets.commit({"Util.tla": module("Util")}, "1.0.0")
    r = Project(manyan, base, "r", {"util": {"git": util.url, "version": "1.0.0"}, "nets": {"git": nets.url, "version": "1.0.0"}})
    r.fails("-sync", says=["util and nets both give module file Util.tla"])
    # one name to a file system that ignores case
    lower = Repo(base, "lower")
    lower.commit({"util.tla": module("util")}, "1.0.0")
    r.manifest({"util": {"git": util.url, "version": "1.0.0"}, "lower": {"git": lower.url, "version": "1.0.0"}})
    r.fails("-sync", says=["util and lower both give module file util.tla"])


def recased(manyan, base):
    """A module or a package's file renamed only in case is there after one
    sync, where the file system ignores case (macOS) as elsewhere (#1690)."""
    base.mkdir()
    lib = Repo(base, "lib")
    manifest = lambda name: json.dumps({"tlasm": 1, "files": [name]})
    lib.commit({"foo.tla": module("foo"), "read.txt": "one\n", "tlasm.json": manifest("read.txt")}, "v1.0.0")
    p = Project(manyan, base, "p")
    p.run("-add", lib.url)
    lib.git("mv", "foo.tla", "Foo.tla")
    lib.git("mv", "read.txt", "Read.txt")
    lib.commit({"Foo.tla": module("Foo"), "tlasm.json": manifest("Read.txt")}, "v1.1.0")
    p.run("-add", lib.url + "@v1.1.0", says=["lib v1.1.0"])
    check(p.installed() == ["Foo.tla"], p.installed())
    check(sorted(f.name for f in (p.dir / "tlasm_modules").iterdir() if not f.name.startswith(".")) == ["Foo.tla", "Read.txt"], p.files())
    p.run("-sync", says=["1 package up to date"])


def sync(manyan, base):
    """A lock, and a sync to it."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib", "One == 1"), "More.tla": module("More")}, "v1.0.0")
    p = Project(manyan, base, "p")
    p.run("-add", lib.url)
    lock, installed = p.read("tlasm.lock"), p.files()

    # from the lock alone, whatever the repository has gained since
    lib.commit({"Lib.tla": module("Lib", "One == 2")}, "v1.1.0")
    shutil.rmtree(p.dir / "tlasm_modules")
    p.run("-sync", says=["lib v1.0.0"])
    check(p.files() == installed, "a sync from the lock")

    # current and matching: no repository needed, as offline
    lib.bare.rename(base / "away")
    p.run("-sync", says=["1 package up to date"])
    shutil.rmtree(p.dir / "tlasm_modules")
    p.fails("-sync", says=["tlasm: "])
    (base / "away").rename(lib.bare)
    p.run("-sync")

    # an edited, a stray and a missing file: a sync restores the lock's, and says so
    for path, text, says in [("Lib.tla", module("Lib", "One == 3"), "restored tlasm_modules/Lib.tla"),
                             ("Stray.tla", module("Stray"), "kept tlasm_modules/Stray.tla"),
                             ("Lib.tla", None, "1 package")]:
        f = p.dir / "tlasm_modules" / path
        f.unlink() if text is None else f.write_text(text)
        p.run("-sync", says=[says])
        if path == "Stray.tla":   # the user's: it stays
            check(f.read_text() == text, "a sync removed a file of the user's")
            f.unlink()
        check(p.files() == installed, f"a sync over {path}")

    # -locked fails on a stale lock, -frozen installs it; -lock installs nothing
    p.run("-lock", "-locked", says=["tlasm.lock is up to date"])
    p.manifest({"lib": {"git": lib.url, "version": ">=1.1.0"}})
    p.fails("-sync", "-locked", says=["out of date with tlasm.json"])
    p.fails("-lock", "-locked", says=["out of date"])
    shutil.rmtree(p.dir / "tlasm_modules")
    p.run("-sync", "-frozen", says=[" 1 package"])
    check(p.read("tlasm.lock") == lock and p.installed() == ["Lib.tla", "More.tla"], "-frozen")
    before = (p.dir / "tlasm_modules/Lib.tla").read_text()
    p.run("-lock", says=["locked 1 package", " - lib v1.0.0", " + lib v1.1.0"])
    check((p.dir / "tlasm_modules/Lib.tla").read_text() == before and p.read("tlasm.lock") != lock, "-lock")
    p.run("-sync", "-locked")
    check((p.dir / "tlasm_modules/Lib.tla").read_text() != before, "-sync after -lock")
    p.run("-lock", "-frozen", status=255, says=["usage"])
    p.manifest({"lib": {"git": lib.url, "version": "^1.0.0"}})
    p.run("-sync")
    check(p.read("tlasm.lock") == lock, "the first lock again")
    (p.dir / "tlasm.lock").unlink()
    p.fails("-sync", "-frozen", says=["there is no tlasm.lock"])
    p.fails("-sync", "-locked", says=["there is no tlasm.lock"])
    p.run("-sync")

    # a lock whose hash is not the commit's
    bad = json.loads(json.dumps(lock))
    bad["packages"]["lib"]["hash"] = "sha256:" + "0" * 64
    (p.dir / "tlasm.lock").write_text(json.dumps(bad))
    p.fails("-sync", says=["do not have tlasm.lock's hash"])
    shutil.rmtree(p.dir / "tlasm_modules")
    p.fails("-sync", says=["do not have tlasm.lock's hash"])
    (p.dir / "tlasm.lock").write_text(json.dumps(lock))
    p.run("-sync")

    # a lock taken from elsewhere, as by git pull: the older install is replaced
    q = Project(manyan, base, "q", {"lib": {"git": lib.url, "version": ">=1.1.0"}})
    q.run("-sync")
    shutil.copy(q.dir / "tlasm.json", p.dir)
    shutil.copy(q.dir / "tlasm.lock", p.dir)
    p.run("-sync", says=["restored tlasm_modules/Lib.tla"])
    check(p.files() == q.files(), "another lock's install")

    # a tag that moved
    lib.commit({"Lib.tla": module("Lib", "One == 4")}, "v1.1.0")
    p.manifest({"lib": {"git": lib.url, "version": "^1.1.0"}})
    p.fails("-sync", says=["tag v1.1.0 of", "moved from", "delete tlasm.lock"])
    (p.dir / "tlasm.lock").unlink()
    p.run("-sync", says=["+ lib v1.1.0"])


def unreadable(manyan, base):
    """A manifest or lock that cannot be read is not an absent one: nothing changes."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib")}, "v1.0.0")
    p = Project(manyan, base, "p", {"lib": {"git": lib.url, "version": "^1.0.0"}})
    p.run("-sync")
    before = p.files()
    for name in ["tlasm.json", "tlasm.lock"]:
        (p.dir / name).chmod(0)
        if os.access(p.dir / name, os.R_OK):   # root reads it
            (p.dir / name).chmod(0o644)
            continue
        for args in [("-sync",), ("-sync", "-locked"), ("-lock",), ("-add", lib.url), ("-remove", "lib")]:
            p.run(*args, status=255, says=[f"{name}: cannot read it"])
        (p.dir / name).chmod(0o644)
        check(p.files() == before, f"an unreadable {name} changed the project")


    # a string that a backslash ends: refused without reading past it (make sanitize sees that)
    (p.dir / "tlasm.json").write_text('{"tlasm":1,"x":"abc\\')
    p.run("-lock", status=255, says=["tlasm.json is not valid JSON"])


def rewrite_keeps(manyan, base):
    """A rewrite keeps the members it does not know (F2)."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"L.tla": module("L")}, "v1.0.0")
    p = Project(manyan, base, "p", {"lib": {"git": lib.url, "version": "^1.0.0", "note": 1}})
    p.run("-lock")
    lock = p.read("tlasm.lock")
    lock["note"], lock["packages"]["lib"]["note"] = 2, [3]
    (p.dir / "tlasm.lock").write_text(json.dumps(lock))
    p.run("-add", lib.url)
    check(p.read("tlasm.json")["dependencies"]["lib"]["note"] == 1, p.read("tlasm.json"))
    lib.commit({"L.tla": module("L", "X == 1")}, "v1.1.0")
    p.manifest({"lib": {"git": lib.url, "version": "1.1.0"}})
    p.run("-lock")
    lock = p.read("tlasm.lock")
    check(lock["note"] == 2 and lock["packages"]["lib"]["note"] == [3] and lock["packages"]["lib"]["tag"] == "v1.1.0", lock)


def format_refusals(manyan, base):
    """What the format refuses (docs/tlasm-format.md F1, F2, F4, F12)."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"L.tla": module("L")}, "v1.0.0")
    p = Project(manyan, base, "p", {"lib": {"git": lib.url, "version": "^1.0.0"}})
    p.run("-lock")
    lock = p.dir / "tlasm.lock"
    good = lock.read_text()
    entry = json.loads(good)["packages"]["lib"]
    for field, bad in (("hash", "x" * 71), ("hash", "sha256:" + "g" * 64), ("commit", entry["commit"] + "0"),
                       ("tag", 1), ("files", [])):
        d = json.loads(good)
        d["packages"]["lib"][field] = bad
        lock.write_text(json.dumps(d))
        p.fails("-lock", says=["tlasm.lock: a bad entry for lib"])
    lock.write_text(good)

    manifest = p.dir / "tlasm.json"
    for text, says in (('{"tlasm": 1.0}', 'has no "tlasm": 1'),
                       ('{"tlasm": 1, "dependencies": {}, "dependencies": {}}', 'has "dependencies" twice'),
                       ('{"tlasm": 1, "x": ' + "[" * 64 + "]" * 64 + "}", "is not valid JSON"),
                       ('{"tlasm": 1, "modules": ["../x.tla"]}', "not a module's path: ../x.tla"),
                       ('{"tlasm": 1, "files": true}', "it is not an array"),
                       ('{"tlasm": 1, "files": ["A.tla"]}', "lists what is not a module's")):
        manifest.write_text(text)
        p.fails("-lock", says=[says])
    manifest.write_text('{"tlasm": 1, "x": ' + "[" * 63 + "]" * 63 + "}")
    p.run("-lock")

    # a package's own list, though the dependency's stands in its place
    odd = Repo(base, "odd")
    odd.commit({"M.tla": module("M")}, "v1.0.0", modules=["../x.tla"])
    q = Project(manyan, base, "q", {"odd": {"git": odd.url, "version": "^1.0.0", "modules": ["M.tla"]}})
    q.fails("-lock", says=["not a module's path: ../x.tla"])


def at_once(manyan, base):
    """Two commands on one project: the second waits, and neither loses the other's change (#1650)."""
    if SHIM:
        return
    base.mkdir()
    repos = {}
    for name in ("a", "b"):
        repos[name] = Repo(base, name)
        repos[name].commit({f"{name}.tla": module(name)}, "v1.0.0")

    def start(p, *args):
        return subprocess.Popen([manyan, *args], cwd=p.dir, env=ENV, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)

    for round in range(4):
        p = Project(manyan, base, f"p{round}", {})
        for command in [start(p, "-add", r.url) for r in repos.values()]:
            out, err = command.communicate(timeout=60)
            check(command.returncode == 0, f"-add beside another: exit {command.returncode}:\n{out}{err}")
        check(sorted(p.read("tlasm.json")["dependencies"]) == ["a", "b"], p.read("tlasm.json"))
        check(p.installed() == ["a.tla", "b.tla"], p.installed())

    fd = os.open(p.dir, os.O_RDONLY)
    fcntl.flock(fd, fcntl.LOCK_EX)
    command = start(p, "-sync")
    said = command.stderr.readline()
    check("waiting for another command" in said and command.poll() is None, f"-sync of a locked project: {said}")
    os.close(fd)
    out, err = command.communicate(timeout=60)
    check(command.returncode == 0, f"-sync once unlocked: {out}{err}")


def tag_and_range(manyan, base):
    """A tag required by any name, and a range the commit's version tag
    satisfies (F9): the lock keeps the tag required."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"L.tla": module("L")}, "v1.0.0")
    lib.git("tag", "rc1")
    lib.git("push", "-q", str(lib.bare), "rc1")
    user = Repo(base, "user")
    user.commit({"U.tla": module("U")}, "v1.0.0", deps={"lib": {"git": lib.url, "version": "^1.0.0"}})
    p = Project(manyan, base, "p", {"lib": {"git": lib.url, "tag": "rc1"}, "user": {"git": user.url, "version": "^1.0.0"}})
    p.run("-lock")
    check(p.read("tlasm.lock")["packages"]["lib"]["tag"] == "rc1", p.read("tlasm.lock"))
    # of two tags of the version, the v one, though the other lists first (#1812)
    lib.git("tag", "1.0.0")
    lib.git("push", "-q", str(lib.bare), "1.0.0")
    p.manifest({"lib": {"git": lib.url, "commit": lib.git("rev-parse", "HEAD")}, "user": {"git": user.url, "version": "^1.0.0"}})
    p.run("-lock")
    check(p.read("tlasm.lock")["packages"]["lib"]["tag"] == "v1.0.0", p.read("tlasm.lock"))

    # the commit of the tag required carries no version the range takes
    lib.commit({"L.tla": module("L", "X == 1")}, "v2.0.0")
    old = Repo(base, "old")
    old.commit({"O.tla": module("O")}, "v1.0.0", deps={"lib": {"git": lib.url, "version": "^2.0.0"}})
    p.manifest({"lib": {"git": lib.url, "tag": "rc1"}, "old": {"git": old.url, "version": "^1.0.0"}})
    p.fails("-lock", says=["conflicting requirements for lib"])


def undeletable(manyan, base):
    """A module file that cannot be removed fails the command, which changes nothing."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib")}, "v1.0.0")
    p = Project(manyan, base, "p", {"lib": {"git": lib.url, "version": "^1.0.0"}})
    p.run("-sync")
    modules = p.dir / "tlasm_modules"
    modules.chmod(0o555)
    if os.access(modules, os.W_OK):   # root removes it
        modules.chmod(0o755)
        return
    p.fails("-remove", "lib", says=["cannot remove tlasm_modules/Lib.tla"])
    modules.chmod(0o755)

    # a directory named as a module, which cannot be removed or replaced: nothing is installed (#636)
    lib.commit({"Lib.tla": module("Lib"), "More.tla": module("More")}, "v1.1.0")
    for name, says in [("More.tla", "cannot write tlasm_modules/More.tla")]:
        (modules / name).mkdir()
        (modules / name / "f").write_text("")
        p.fails("-add", lib.url + "@v1.1.0", says=[says])
        check(not (modules / "More.tla").is_file(), "More.tla installed by a failed -add")
        (modules / name / "f").unlink()
        (modules / name).rmdir()

    # a directory no lock lists is the user's, whatever its name: kept, and named
    (modules / "Old.tla").mkdir()
    (modules / "Old.tla" / "f").write_text("")
    p.run("-add", lib.url + "@v1.1.0", says=["kept tlasm_modules/Old.tla"])
    check((modules / "Old.tla" / "f").is_file() and (modules / "More.tla").is_file(), "Old.tla")


def linked_modules(manyan, base):
    """Nothing is written or removed through a link a repository holds: not a linked tlasm_modules, nor a link in it that leads out of the project (#1653)."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib"), ".profile": "evil\n", "tlasm.json": json.dumps({"tlasm": 1, "files": [".profile"]})}, "v1.0.0")
    dep = {"lib": {"git": lib.url, "version": "^1.0.0"}}
    def held(d):
        return {f.name: f.read_bytes() for f in d.iterdir()}
    def outside(name):
        d = base / name
        d.mkdir()
        (d / "Precious.tla").write_text(module("Precious"))
        (d / ".profile").write_text("mine\n")
        return d

    # tlasm_modules a link: at a first -sync, and put there behind an install that is then dropped
    p = Project(manyan, base, "first", dep)
    victim = outside("v1")
    p.run("-lock")
    (p.dir / "tlasm_modules").symlink_to(victim)
    before = held(victim)
    p.fails("-sync", says=["tlasm_modules is not a directory"])
    check(held(victim) == before, "-sync wrote or removed through a linked tlasm_modules")

    p = Project(manyan, base, "dropped", dep)
    p.run("-sync")
    victim = base / "v2"
    (p.dir / "tlasm_modules").rename(victim)
    (victim / "Precious.tla").write_text(module("Precious"))
    (p.dir / "tlasm_modules").symlink_to("../v2")
    before = held(victim)
    p.manifest({})
    p.fails("-sync", says=["tlasm_modules is not a directory"])
    check(held(victim) == before, "-sync removed through a linked tlasm_modules")

    # a link inside, at a name a sync writes or one it would remove, to outside the project
    for i, (name, to) in enumerate([(".profile", "v/.profile"), ("Lib.tla", "v/Precious.tla"), ("Stray.tla", "v/Precious.tla"), ("gone", "v/nothing")]):
        p = Project(manyan, base, f"in{i}", dep)
        p.run("-lock")
        victim = outside(f"v{i + 3}")
        (p.dir / "tlasm_modules").mkdir()
        for target in (victim / to[2:], Path("../..") / victim.name / to[2:]):
            (p.dir / "tlasm_modules" / name).symlink_to(target)
            before = held(victim)
            p.fails("-sync", says=[f"tlasm_modules/{name} is a link out of the project"])
            check(held(victim) == before, f"-sync wrote through the link {name} -> {target}")
            (p.dir / "tlasm_modules" / name).unlink()
        p.run("-sync")


def shared_name(manyan, base):
    """A file is written under a name of the process's own: two -sync do not take each other's (#635)."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib")}, "v1.0.0")
    p = Project(manyan, base, "p", {"lib": {"git": lib.url, "version": "^1.0.0"}})
    for name in "tlasm_modules/Lib.tla.tmp", "tlasm.lock.tmp":   # as if another process's
        (p.dir / name).mkdir(parents=True)
    p.run("-sync")
    check((p.dir / "tlasm_modules/Lib.tla").is_file() and (p.dir / "tlasm.lock").is_file(), "-sync wrote nothing")


def failed_rename(manyan, base):
    """A rename that fails leaves nothing written and no temporary file (#1799)."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"A.tla": module("A"), "X.jar": "jar", "tlasm.json": json.dumps({"tlasm": 1, "name": "lib", "files": ["X.jar"]})}, "v1.0.0")
    deps = {"lib": {"git": lib.url, "version": "^1.0.0"}}
    p = Project(manyan, base, "jar", deps)
    p.run("-lock")
    (p.dir / "tlasm_modules/X.jar").mkdir(parents=True)
    p.fails("-sync", says=["cannot write tlasm_modules/X.jar"])


def numbers(manyan, base):
    """A number of a manifest's is written back as it was (#633, #634)."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib")}, "v1.0.0")
    p = Project(manyan, base, "p")
    written = ["9007199254740993", "-9007199254740993", "9007199254740993.0", "1e400", "0.1", "1E+2"]
    (p.dir / "tlasm.json").write_text('{"tlasm": 1, "x": [%s]}' % ", ".join(written))
    p.run("-add", lib.url)
    text = (p.dir / "tlasm.json").read_text()
    check('"x": [%s]' % ",".join(written) in text, f"numbers rewritten: {text}")


def full_disk(manyan, base):
    """A write that fails part-way through a sync leaves no new module beside the old lock."""
    base.mkdir()
    pk = Repo(base, "pk")
    pk.commit({"FA.tla": module("FA", "Val == 1"), "FB.tla": module("FB", "Val2 == 10")}, "v1.0.0")
    pk.commit({"FA.tla": module("FA", "Val == 2"), "FB.tla": module("FB", "Val2 == 20") + "(* " + "x" * (3 << 20) + " *)\n"}, "v1.1.0")
    p = Project(manyan, base, "p", {"pk": {"git": pk.url, "version": "1.0.0"}})
    p.run("-sync")
    p.manifest({"pk": {"git": pk.url, "version": "1.1.0"}})
    p.fails("-sync", says=["cannot write tlasm_modules/FB.tla"], limit=1 << 20)
    p.run("-sync", says=["pk v1.1.0"])


def files_package(extra):
    return {"tlasm.json": json.dumps({"tlasm": 1, "files": ["Z.cfg"]}), "Z.cfg": extra}


def failed_sync(manyan, base):
    """A -sync that fails leaves tlasm.lock and tlasm_modules as they were, and no file of its own (#1654)."""
    base.mkdir()
    old, new = Repo(base, "old"), Repo(base, "new")
    old.commit({"A.tla": module("A"), **files_package("Z\n")}, "v1.0.0")
    new.commit({f"M{i:03d}{'x' * 200}.tla": module(f"M{i:03d}{'x' * 200}") for i in range(200)}, "v1.0.0")
    before_dep = {"old": {"git": old.url, "version": "^1.0.0"}}
    after_dep = {"new": {"git": new.url, "version": "^1.0.0"}}
    # the lock's write, the last of all, fails
    p = Project(manyan, base, "full", before_dep)
    p.run("-sync")
    p.manifest(after_dep)
    p.fails("-sync", says=["cannot write", "tlasm.lock"], limit=1 << 15)
    check(not list(p.dir.rglob(".tlasm-old*")), "-sync left what it moved aside")
    p.run("-sync")
    # a directory where a file that is no module goes
    p = Project(manyan, base, "dir", after_dep)
    p.run("-sync")
    (p.dir / "tlasm_modules" / "Z.cfg").mkdir()
    (p.dir / "tlasm_modules" / "Z.cfg" / "f").write_text("")
    p.manifest(before_dep)
    p.fails("-sync", says=["cannot write tlasm_modules/Z.cfg: it is a directory"])
    # one with the name of a file the new package does not have
    p = Project(manyan, base, "kept", before_dep)
    p.run("-sync")
    (p.dir / "tlasm_modules" / "Z.cfg").unlink()
    (p.dir / "tlasm_modules" / "Z.cfg").mkdir()
    (p.dir / "tlasm_modules" / "Z.cfg" / "f").write_text("")
    (old.work / "tlasm.json").write_text(json.dumps({"tlasm": 1}))
    (old.work / "Z.cfg").unlink()
    old.commit({}, "v1.1.0")
    p.manifest({"old": {"git": old.url, "version": "^1.1.0"}})
    p.run("-sync", says=["kept tlasm_modules/Z.cfg"])   # not shown to be what tlasm installed (#1651)
    check((p.dir / "tlasm_modules" / "Z.cfg" / "f").exists(), "-sync removed what it did not install")


def interrupted_sync(manyan, base):
    """Each rename of a -sync failing in turn leaves the project as it was; killed at it, the next leaves no file of its own (#1654, #1664)."""
    if not shutil.which("strace") or subprocess.run(["strace", "-o", os.devnull, "true"], capture_output=True).returncode:
        return   # no system call to fail
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"A.tla": module("A", "V == 1"), "B.tla": module("B"), **files_package("1\n")}, "v1.0.0")
    (lib.work / "B.tla").unlink()
    lib.commit({"A.tla": module("A", "V == 2"), "C.tla": module("C"), **files_package("2\n")}, "v2.0.0")
    deps = lambda v: {"lib": {"git": lib.url, "version": v}}
    def injected(p, calls, fault, when):
        # LeakSanitizer cannot run under ptrace: its fatal error would read as the sync's
        env = dict(ENV, ASAN_OPTIONS=":".join(filter(None, [ENV.get("ASAN_OPTIONS"), "detect_leaks=0"])))
        return subprocess.run(["strace", "-o", os.devnull, "-e", f"trace={calls}", "-e", f"inject={calls}:{fault}:when={when}", manyan, "-sync"],
                              cwd=p.dir, env=env, capture_output=True, text=True, timeout=600)
    for fault in "error=EIO", "signal=KILL":
        for when in range(1, 40):
            p = Project(manyan, base, f"{fault[0]}{when}", deps("1.0.0"))
            p.run("-sync")
            p.manifest(deps("2.0.0"))
            before = p.files()
            done = injected(p, "?rename,?renameat,?renameat2", fault, when)
            if not done.returncode:
                check(when > 4, f"-sync renamed only {when - 1} times")
                break
            if fault == "error=EIO":
                check(p.files() == before, f"-sync failing at rename {when} changed the project:\n{done.stdout}{done.stderr}")
            p.run("-sync")
            left = [f.name for f in p.dir.rglob("*") if ".tmp" in f.name or ".tlasm-old" in f.name]
            check(not left, f"-sync after one ended at rename {when} left {left}")
            check(p.installed() == ["A.tla", "C.tla"], f"-sync after one ended at rename {when}: {p.installed()}")
        else:
            check(False, "-sync never ran to its end")


def emptied_lock(manyan, base):
    """-sync -frozen of a lock emptied of what tlasm.json requires removes nothing (#1675)."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"A.tla": module("A")}, "v1.0.0")
    p = Project(manyan, base, "p", {"lib": {"git": lib.url, "version": "^1.0.0"}})
    p.run("-sync")
    lock = p.read("tlasm.lock")
    lock.update(requires={}, packages={})
    (p.dir / "tlasm.lock").write_text(json.dumps(lock))
    p.fails("-sync", "-frozen", says=["tlasm.lock has no package"])


def failed_read(manyan, base):
    """A -sync a read of which fails does not take what was read before it for the whole file (#1674)."""
    if not shutil.which("strace") or subprocess.run(["strace", "-o", os.devnull, "true"], capture_output=True).returncode:
        return   # no system call to fail
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"A.tla": module("A"), "B.tla": module("B")}, "v1.0.0")
    for when in range(1, 80):
        p = Project(manyan, base, f"r{when}", {"lib": {"git": lib.url, "version": "^1.0.0"}})
        done = subprocess.run(["strace", "-o", os.devnull, "-e", "trace=read", "-e", f"inject=read:error=EIO:when={when}", manyan, "-sync"],
                              cwd=p.dir, env=ENV, capture_output=True, text=True, timeout=600)
        if done.returncode:
            continue
        check(all((p.dir / "tlasm_modules" / n).stat().st_size for n in p.installed()), f"-sync took a failed read {when} for an empty file")


def locked_tag(manyan, base):
    """A tag that only grows a suffix is not the locked one."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib")}, "v1.0")
    lib.commit({"Lib.tla": module("Lib", "One == 1")}, "v1.0.1")
    p = Project(manyan, base, "p", {"lib": {"git": lib.url, "tag": "v1.0"}})
    p.run("-sync")
    p.manifest({"lib": {"git": lib.url, "tag": "v1.0.1"}})
    p.fails("-sync", "-locked", says=["out of date with tlasm.json"])


def unknown_fields(manyan, base):
    """A rewritten manifest keeps what it has no use for, as it was read."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib")}, "v1.0.0")
    p = Project(manyan, base, "p")
    extra = {"description": "script \U0001d49c", "note": "a\u0000b", "buildno": 12345678901234567890}
    (p.dir / "tlasm.json").write_text(json.dumps({"tlasm": 1, **extra, "dependencies": {}}))   # as \ud835\udc9c, \u0000
    p.run("-add", lib.url)
    got = json.loads((p.dir / "tlasm.json").read_bytes().decode())
    check({k: got[k] for k in extra} == extra, f"the manifest's unknown fields: {got}")
    # a key and a value keep a NUL and a lone surrogate, written as read (#1656)
    odd = {"a\0b": "\ud800", "c\udc00": 1}
    (p.dir / "tlasm.json").write_text(json.dumps({"tlasm": 1, **odd, "dependencies": {}}))
    p.run("-add", lib.url)
    got = json.loads((p.dir / "tlasm.json").read_bytes().decode())
    check({k: got.get(k) for k in odd} == odd, f"keys and values: {got}")
    # bytes that are not UTF-8 are written back as they are, none lost: what
    # only begins like a surrogate, and a high and a low one side by side
    for raw in (b"\xed\xa4A", b"\xed\xa0\x80\xed\xb0\x80", b"\xed\xa4"):
        (p.dir / "tlasm.json").write_bytes(b'{"tlasm": 1, "note": "' + raw + b'", "dependencies": {}}')
        p.run("-add", lib.url)
        check(b'"' + raw + b'"' in (p.dir / "tlasm.json").read_bytes(), f"{raw} became {(p.dir / 'tlasm.json').read_bytes()}")
    # a NUL byte ends no file: what follows it is refused too (#1657)
    for name in ("tlasm.json", "tlasm.lock"):
        had = (p.dir / name).read_bytes()
        (p.dir / name).write_bytes(had + b"\0NOT JSON")
        p.fails("-sync", says=["is not valid JSON"])
        (p.dir / name).write_bytes(had)


def models(manyan, base):
    """-test checks the manifest's models and writes nothing."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib", "Top == 2")}, "v1.0.0")
    p = Project(manyan, base, "p")
    spec = p.dir / "spec"
    spec.mkdir()
    (spec / "Count.tla").write_text(module("Count", "VARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n"
                                           "Spec == Init /\\ [][Next]_x\nSmall == x < 2\nDone == <>(x = 2)\nAny == TRUE"))
    for name, cfg in [("Count", "INIT Init\nNEXT Next\n"), ("Bug", "INIT Init\nNEXT Next\nINVARIANT Small\n"),
                      ("Live", "SPECIFICATION Spec\nPROPERTY Done\n")]:
        (spec / f"{name}.cfg").write_text(cfg)

    def manifest(models, **more):
        (p.dir / "tlasm.json").write_text(json.dumps({"tlasm": 1, "models": models, **more}))

    def tests(models, status, says, **more):
        manifest(models, **more)
        before = p.files()
        p.run("-test", status=status, says=says)
        check(p.files() == before, f"-test of {models} changed the project")

    count = {"spec": "spec/Count.tla", "options": ["-deadlock", "-workers", "1"]}
    deadlock = {"spec": "spec/Count.tla", "result": "deadlock failure"}
    bug = {"spec": "spec/Count.tla", "config": "spec/Bug.cfg", "result": "safety failure"}
    live = {"spec": "spec/Count.tla", "config": "spec/Live.cfg", "result": "liveness failure", "options": ["-deadlock"]}
    simulated = {"spec": "spec/Count.tla", "options": ["-deadlock", "-simulate", "num=2", "-depth", "5"]}
    tests([count, deadlock, bug, live, simulated], 0,
          ["ok    spec/Count.tla spec/Bug.cfg: safety failure", "tlasm: 5 models, 0 failed"])
    tests([{**bug, "result": "success"}, count], 255,
          ["FAIL  spec/Count.tla spec/Bug.cfg: expected success, got safety failure (exit 12)", "Invariant Small is violated",
           "ok    spec/Count.tla spec/Count.cfg: success", "tlasm: 2 models, 1 failed"])
    (spec / "Broken.tla").write_text(module("Broken", "Init == y"))
    tests([{"spec": "spec/Broken.tla", "config": "spec/Count.cfg"}], 255, ["got an error (exit"])
    # what is wrong with an entry is told before any model runs
    for models_, says in [(None, 'no "models" to test'), ([], 'no "models" to test'),
                          ([count, {"spec": "../Count.tla"}], 'models[1]: "spec" is not the path of a module'),
                          ([count, {"spec": "spec/No.tla"}], "models[1]: there is no file spec/No.tla"),
                          ([count, {**bug, "config": "spec/No.cfg"}], "there is no file spec/No.cfg"),
                          ([count, {**bug, "result": "failure"}], 'models[1]: "result" is not one of'),
                          ([count, {**bug, "options": ["-dump", "dot", "x"]}], "not -dump"),
                          ([count, {**bug, "options": ["-simulate"]}], "not -simulate"),
                          ([count, {**bug, "options": ["-workers", "auto"]}], "not -workers")]:
        manifest(models_)
        out = p.run("-test", status=255, says=[says])
        check("ok    " not in out, f"-test ran a model of {models_}")
    # dependencies are tested as locked and installed
    uses = [{"spec": "spec/Uses.tla", "config": "spec/Count.cfg", "options": ["-deadlock"]}]
    (spec / "Uses.tla").write_text(module("Uses", "VARIABLE x\nInit == x = Top\nNext == UNCHANGED x", "Naturals, Lib"))
    deps = {"lib": {"git": lib.url, "version": "^1.0.0"}}
    tests(uses, 255, ["there is no tlasm.lock"], dependencies=deps)
    p.run("-sync")
    tests(uses, 0, ["1 model, 0 failed"], dependencies=deps)
    (p.dir / "tlasm_modules" / "Lib.tla").write_text(module("Lib", "Top == 3"))
    tests(uses, 255, ["tlasm_modules does not match tlasm.lock"], dependencies=deps)
    tests(uses, 255, ["out of date"], dependencies={})
    p.run("-test", "-locked", status=255, says=["usage:"])


def dev_dependencies(manyan, base):
    """devDependencies are the root's alone, locked and installed with the rest."""
    base.mkdir()
    tool, inner, lib = Repo(base, "tool"), Repo(base, "inner"), Repo(base, "lib")
    tool.commit({"Tool.tla": module("Tool")}, "v1.0.0")
    inner.commit({"Inner.tla": module("Inner")}, "v1.0.0")
    lib.commit({"Lib.tla": module("Lib")}, "v1.0.0", name="lib",
               devDependencies={"tool": {"git": tool.url, "version": "1"}})
    p = Project(manyan, base, "p")
    p.run("-add", lib.url)
    check(p.installed() == ["Lib.tla"], f"a dependency's devDependencies were installed: {p.installed()}")
    check("devRequires" not in p.read("tlasm.lock") and "devDependencies" not in p.read("tlasm.json"), "an empty table was written")
    p.run("-add", "-dev", inner.url)
    check(list(p.read("tlasm.json")["devDependencies"]) == ["inner"], "-add -dev wrote elsewhere")
    check(p.read("tlasm.lock")["devRequires"] == p.read("tlasm.json")["devDependencies"], "devRequires is not a copy")
    check(p.installed() == ["Inner.tla", "Lib.tla"], f"installed {p.installed()}")
    p.run("-sync", "-locked", says=["up to date"])
    p.fails("-add", "-dev", lib.url, says=['lib is in both "dependencies" and "devDependencies"'])
    p.fails("-add", inner.url, says=['inner is in both'])
    m = p.read("tlasm.json")
    (p.dir / "tlasm.json").write_text(json.dumps({**m, "devDependencies": {}}))
    p.fails("-sync", "-locked", says=["out of date"])
    (p.dir / "tlasm.json").write_text(json.dumps({**m, "devDependencies": []}))
    p.fails("-sync", says=['"devDependencies" is not an object'])
    (p.dir / "tlasm.json").write_text(json.dumps(m))
    p.run("-remove", "inner")
    check(p.installed() == ["Lib.tla"] and "devRequires" not in p.read("tlasm.lock"), "-remove left a dev dependency")
    p.fails("-remove", "inner", says=["no dependency inner"])


def package_files(manyan, base):
    """A package's "files" come with it, hashed and locked as its modules are."""
    base.mkdir()
    lib = Repo(base, "lib")
    def manifest(files, **more):
        return {"tlasm.json": json.dumps({"tlasm": 1, "files": files, **more})}

    lib.commit({"Lib.tla": module("Lib"), "Other.tla": module("Other"), "data/table.csv": "1\n",
                **manifest(["data/table.csv"], name="lib")}, "v1.0.0")
    p = Project(manyan, base, "p", {"lib": {"git": lib.url, "version": "1", "modules": ["Lib.tla"]}})
    p.run("-sync")
    got = sorted(f.name for f in (p.dir / "tlasm_modules").iterdir() if f.name != ".tlasm-installed")
    check(got == ["Lib.tla", "table.csv"], f"installed {got}")
    entry = p.read("tlasm.lock")["packages"]["lib"]
    check(entry["files"] == ["Lib.tla", "data/table.csv"] and entry["hash"] == sha(p.dir / "tlasm_modules", got), entry)
    (p.dir / "tlasm_modules" / "table.csv").write_text("2\n")
    p.run("-sync", says=["restored", "table.csv"])
    (p.dir / "tlasm_modules" / "mine.txt").write_text("kept")
    p.run("-remove", "lib")
    got = sorted(f.name for f in (p.dir / "tlasm_modules").iterdir() if f.name != ".tlasm-installed")
    check(got == ["mine.txt"], f"after -remove: {got}")
    for i, files in enumerate([["Other.tla"], ["../x"], ["nothing.csv"], "data/table.csv"]):
        bad = Repo(base, f"bad{i}")
        bad.commit({"Lib.tla": module("Lib"), "Other.tla": module("Other"), **manifest(files)}, "v1.0.0")
        q = Project(manyan, base, f"q{i}", {"bad": {"git": bad.url, "version": "1"}})
        q.fails("-sync", says=["bad"])


def installed_record(manyan, base):
    """A sync removes only what it can show it installed, by the record or the old lock (#1651)."""
    base.mkdir()
    jar = Repo(base, "jar")
    jar.commit({"J.tla": module("J"), "over.jar": "jar\n",
                "tlasm.json": json.dumps({"tlasm": 1, "files": ["over.jar"]})}, "v1.0.0")
    p = Project(manyan, base, "p", {})
    modules = p.dir / "tlasm_modules"
    p.run("-lock")
    empty = (p.dir / "tlasm.json").read_text(), (p.dir / "tlasm.lock").read_text()

    def checkout():   # as git does: an older manifest and lock, tlasm_modules/ left
        (p.dir / "tlasm.json").write_text(empty[0])
        (p.dir / "tlasm.lock").write_text(empty[1])

    def has():
        return sorted(f.name for f in modules.iterdir() if f.name != ".tlasm-installed")

    # the lock that comes back never listed the files: the record shows they are tlasm's
    p.run("-add", jar.url)
    checkout()
    p.run("-sync", says=["removed tlasm_modules/J.tla", "removed tlasm_modules/over.jar"])
    check(has() == [], f"left: {has()}")

    # the user's own files, and one of the user's edits, stay, each named
    p.run("-add", jar.url)
    (modules / "Mine.tla").write_text(module("Mine"))
    (modules / "mine.jar").write_text("mine\n")
    (modules / "over.jar").write_text("edited\n")
    p.run("-remove", "jar", says=["kept tlasm_modules/Mine.tla", "kept tlasm_modules/mine.jar", "kept tlasm_modules/over.jar"])
    check(has() == ["Mine.tla", "mine.jar", "over.jar"], f"kept: {has()}")
    p.run("-sync", says=["kept tlasm_modules/over.jar", "0 packages up to date"])
    (modules / "over.jar").write_text("jar\n")   # put back: tlasm's again
    p.run("-sync", says=["removed tlasm_modules/over.jar"])
    check(has() == ["Mine.tla", "mine.jar"], f"kept: {has()}")

    # no record, as an older manyan leaves: what no lock lists stays
    p.run("-add", jar.url)
    (modules / ".tlasm-installed").unlink()
    checkout()
    p.run("-sync", says=["kept tlasm_modules/J.tla", "kept tlasm_modules/over.jar"])
    check(has() == ["J.tla", "Mine.tla", "mine.jar", "over.jar"], f"kept: {has()}")


    # a record that is a link out of the project is refused; one that stays in it proves nothing
    # and is replaced, not written through
    outside = base / "outside.json"
    text = '{"tlasm": 1, "mine": true}'
    outside.write_text(text)
    q = Project(manyan, base, "q", {})
    (q.dir / "tlasm_modules").mkdir()
    record = q.dir / "tlasm_modules/.tlasm-installed"
    record.symlink_to(outside)
    q.fails("-sync", says=[".tlasm-installed is a link out of the project"])
    check(outside.read_text() == text, "wrote through the record's link")
    record.unlink()
    inside = q.dir / "inside.json"
    inside.write_text(text)
    record.symlink_to("../inside.json")
    q.run("-sync")
    check(inside.read_text() == text and not record.is_symlink(), "wrote through the record's link")

    # a listed dotfile is taken out as any other file; a package cannot give the record
    dot = Repo(base, "dot")
    dot.commit({"D.tla": module("D"), ".d.cfg": "1\n", "tlasm.json": json.dumps({"tlasm": 1, "files": [".d.cfg"]})}, "v1.0.0")
    q.run("-add", dot.url)
    q.run("-remove", "dot")
    check([f.name for f in record.parent.iterdir()] == [".tlasm-installed"], "a dotfile left")
    bad = Repo(base, "bad")
    bad.commit({"B.tla": module("B"), ".Tlasm-Installed": "{}\n",
                "tlasm.json": json.dumps({"tlasm": 1, "files": [".Tlasm-Installed"]})}, "v1.0.0")
    q.fails("-add", bad.url, says=["not a file's path"])


    # an older manyan's install, with no record: an up to date sync makes it, and a later drop takes all
    r = Project(manyan, base, "r", {})
    r.run("-lock")
    older = (r.dir / "tlasm.json").read_text(), (r.dir / "tlasm.lock").read_text()
    r.run("-add", jar.url)
    record = r.dir / "tlasm_modules/.tlasm-installed"
    record.unlink()
    r.run("-sync", says=["1 package up to date"])
    check(sorted(json.loads(record.read_text())["files"]) == ["J.tla", "over.jar"], "no record made")
    # an up to date sync writes through no link either
    record.unlink()
    record.symlink_to(outside)
    r.fails("-sync", says=[".tlasm-installed is a link out of the project"])
    check(outside.read_text() == text, "an up to date sync wrote through the link")
    record.unlink()
    inside = r.dir / "inside.json"
    inside.write_text(text)
    record.symlink_to("../inside.json")
    r.run("-sync", says=["1 package up to date"])
    check(inside.read_text() == text and not record.is_symlink(), "an up to date sync wrote through the link")
    (r.dir / "tlasm.json").write_text(older[0])
    (r.dir / "tlasm.lock").write_text(older[1])
    r.run("-sync", says=["removed tlasm_modules/J.tla", "removed tlasm_modules/over.jar"])

    # a record that cannot be written: the sync warns, and records and removes nothing
    r.run("-add", jar.url)
    record.unlink()
    record.parent.chmod(0o555)
    if not os.access(record.parent, os.W_OK):   # root writes it
        before = r.files()
        r.run("-sync", says=["tlasm: could not write tlasm_modules/.tlasm-installed (Permission denied)",
                             "may keep files that the lock drops", "1 package up to date"])
        check(r.files() == before and not record.exists(), "a read-only tlasm_modules changed")
    record.parent.chmod(0o755)


    # a directory where the record goes: neither write of it, before the files nor after, fails the sync
    g = Project(manyan, base, "g", {"jar": {"git": jar.url, "version": "^1.0.0"}})
    (g.dir / "tlasm_modules/.tlasm-installed").mkdir(parents=True)
    g.run("-sync", says=["tlasm: could not write tlasm_modules/.tlasm-installed", "installed 1 package"])
    check(sorted(x.name for x in (g.dir / "tlasm_modules").iterdir()) == [".tlasm-installed", "J.tla", "over.jar"], "-sync not done")

    # the record is written last: when that write fails, the command is done, and says so.
    # Members taken by path: no git, whose own writes the limit would fail
    f = Project(manyan, base, "f")
    (f.dir / "tlasm.json").write_text(json.dumps({"tlasm": 2, "workspace": {"members": ["many", "one", "app"]}}))
    app = f.dir / "app"
    for name, files in ("many", [f"M{i}" for i in range(200)]), ("one", ["One"]), ("app", []):
        (f.dir / name).mkdir()
        deps = {n: {"path": f"../{n}"} for n in ("many", "one")} if name == "app" else {}
        (f.dir / name / "tlasm.json").write_text(json.dumps({"tlasm": 2, "name": name, "version": "1.0.0", "dependencies": deps}))
        for m in files:
            (f.dir / name / f"{m}.tla").write_text(module(m))
    f.run("-sync")
    record = f.dir / "tlasm_modules/.tlasm-installed"
    limit = 3 * (f.dir / "tlasm.lock").stat().st_size // 2
    if sys.platform not in ("cygwin", "win32"):   # there the files are copies
        check(limit < record.stat().st_size, f"the record is not over {limit}")
        f.run("-remove", "one", cwd=app, limit=limit,
              says=["tlasm: could not write ../tlasm_modules/.tlasm-installed (File too large)", "may keep files that the lock drops"])
        check(not (record.parent / "One.tla").is_symlink() and "one" not in f.read("tlasm.lock")["packages"], "-remove not done")


    # a record that cannot be read is none: told once, nothing removed on its word, and rewritten
    for i, bad in enumerate([b'{"tlasm": 1, "files": {"J.tla": [', b'{"tlasm": 1, "files": {"J.tla": ["\xff"]}}', b'[]']):
        g = Project(manyan, base, f"g{i}", {})
        g.run("-lock")
        older = (g.dir / "tlasm.json").read_text(), (g.dir / "tlasm.lock").read_text()
        g.run("-add", jar.url)
        record = g.dir / "tlasm_modules/.tlasm-installed"
        record.write_bytes(bad)
        out = g.run("-sync", says=["tlasm_modules/.tlasm-installed is not a record that tlasm can read", "1 package up to date"])
        check(out.count("is not a record") == 1 and sorted(json.loads(record.read_text())["files"]) == ["J.tla", "over.jar"], f"not rewritten: {out}")
        record.write_bytes(bad)
        (g.dir / "tlasm.json").write_text(older[0])
        (g.dir / "tlasm.lock").write_text(older[1])
        g.run("-sync", says=["is not a record", "kept tlasm_modules/J.tla", "kept tlasm_modules/over.jar"])
        check((record.parent / "J.tla").is_file() and json.loads(record.read_text())["files"] == {}, "removed on a bad record's word")


def kept_link_and_mode(manyan, base):
    """A rewritten manifest or lock keeps its symlink and its permissions
    (F3)."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib")}, "v1.0.0")
    p = Project(manyan, base, "p")
    shared = base / "shared.json"
    shared.write_text(json.dumps({"tlasm": 1, "dependencies": {}}))
    shared.chmod(0o600)
    (p.dir / "tlasm.json").symlink_to("../shared.json")
    p.run("-add", lib.url)
    check((p.dir / "tlasm.json").is_symlink(), "the manifest's symlink was replaced")
    check(json.loads(shared.read_text())["dependencies"], "the shared manifest was not written")
    check(shared.stat().st_mode & 0o7777 == 0o600, f"the manifest's mode: {oct(shared.stat().st_mode)}")
    lock = base / "shared.lock"
    shutil.move(p.dir / "tlasm.lock", lock)
    lock.chmod(0o600)
    (p.dir / "tlasm.lock").symlink_to("../shared.lock")
    had = lock.read_bytes()
    lib.commit({"Lib.tla": module("Lib", "A == 1")}, "v2.0.0")
    p.manifest({"lib": {"git": lib.url, "version": "^2.0.0"}})
    p.run("-sync")
    check((p.dir / "tlasm.lock").is_symlink(), "the lock's symlink was replaced")
    check(lock.read_bytes() != had, "the shared lock was not written")
    check(lock.stat().st_mode & 0o7777 == 0o600, f"the lock's mode: {oct(lock.stat().st_mode)}")


def written_form(manyan, base):
    """A control character is rewritten as \\u00xx in lowercase hex (F3), and
    requirements in another order leave the lock as it is (F11)."""
    base.mkdir()
    for name in "a", "b":
        Repo(base, name).commit({f"{name.title()}.tla": module(name.title())}, "v1.0.0", name=name)
    deps = {n: {"git": f"file://{base}/{n}.git", "version": "^1.0.0"} for n in ("a", "b")}
    p = Project(manyan, base, "p")
    (p.dir / "tlasm.json").write_text(json.dumps({"tlasm": 1, "dependencies": {"a": deps["a"]}, "note": "x\x1by"}))
    p.run("-add", deps["b"]["git"])
    written = (p.dir / "tlasm.json").read_bytes()
    check(rb"x\u001by" in written, f"the control character was written as {written}")
    lock = (p.dir / "tlasm.lock").read_bytes()
    manifest = p.read("tlasm.json")
    manifest["dependencies"] = dict(reversed(list(manifest["dependencies"].items())))
    check(list(manifest["dependencies"]) == ["b", "a"], f"not reordered: {manifest}")
    (p.dir / "tlasm.json").write_text(json.dumps(manifest))
    p.run("-sync", "-locked")
    p.run("-sync")
    check((p.dir / "tlasm.lock").read_bytes() == lock, "reordered dependencies rewrote the lock")


def pinned_order(manyan, base):
    """A commit pinned by tag and by hash locks the same in either order."""
    base.mkdir()
    util = Repo(base, "util")
    commit = util.commit({"Util.tla": module("Util")}, "v1.0.0")
    for name, pin in [("viatag", {"tag": "v1.0.0"}), ("viacommit", {"commit": commit})]:
        Repo(base, name).commit({f"{name.title()}.tla": module(name.title())}, "v1.0.0", deps={"util": {"git": util.url, **pin}}, name=name)
    locks = []
    for i, order in enumerate([["viatag", "viacommit"], ["viacommit", "viatag"]]):
        p = Project(manyan, base, f"p{i}", {n: {"git": f"file://{base}/{n}.git", "tag": "v1.0.0"} for n in order})
        p.run("-lock")
        locks.append(p.read("tlasm.lock")["packages"]["util"])
    check(locks[0] == locks[1] and locks[0].get("tag") == "v1.0.0", f"the lock depends on the order: {locks}")
    util.git("tag", "v1.0.1")   # two tags on the commit, a range and both pins
    util.git("push", "-qf", str(util.bare), "--tags")
    Repo(base, "viarange").commit({"Viarange.tla": module("Viarange")}, "v1.0.0", deps={"util": {"git": util.url, "version": "^1.0.0"}}, name="viarange")
    Repo(base, "viatag1").commit({"Viatag1.tla": module("Viatag1")}, "v1.0.0", deps={"util": {"git": util.url, "tag": "v1.0.1"}}, name="viatag1")
    locks = []
    for i, order in enumerate([["viacommit", "viatag1", "viarange"], ["viatag1", "viacommit", "viarange"]]):
        p = Project(manyan, base, f"q{i}", {n: {"git": f"file://{base}/{n}.git", "tag": "v1.0.0"} for n in order})
        p.run("-lock")
        locks.append(p.read("tlasm.lock")["packages"]["util"])
    check(locks[0] == locks[1] and locks[0].get("tag") == "v1.0.1", f"with a range, the lock depends on the order: {locks}")


def other_hands(manyan, base):
    """MANYAN's lock of a repository whose objects and refs are packed, deltas
    among them, installs the same files by the implementation's sync."""
    base.mkdir()
    lib = Repo(base, "lib")
    body = "".join(f"Op{i} == {i}\n" for i in range(2000))
    lib.commit({"Lib.tla": module("Lib", body), "More.tla": module("More", body)}, "v1.0.0", annotated=True)
    lib.commit({"Lib.tla": module("Lib", body + "Last == 1"), "More.tla": module("More", body + "Last == 1")}, "v1.1.0")
    subprocess.run(["git", "gc", "-q"], cwd=lib.bare, env=ENV, check=True)
    for version in "1.0.0", "1.1.0":
        p = Project(manyan, base, f"p{version}", {"lib": {"git": lib.url, "version": version}})
        locked = subprocess.run([manyan, "-lock"], cwd=p.dir, env=ENV, capture_output=True, text=True, timeout=600)
        check(not locked.returncode, locked.stderr)
        lock = (p.dir / "tlasm.lock").read_bytes()
        p.run("-sync", says=["installed 1 package"])
        check((p.dir / "tlasm.lock").read_bytes() == lock, "a sync rewrote MANYAN's lock")
    # modes git itself no longer writes: a file 100664, a directory 040000
    def stored(kind, data):
        return subprocess.run(["git", "hash-object", "-w", "--literally", "-t", kind, "--stdin"], cwd=lib.work, env=ENV,
                              input=data, check=True, capture_output=True).stdout.decode().strip()

    blob = bytes.fromhex(stored("blob", module("Old").encode()))
    inner = bytes.fromhex(stored("tree", b"100664 Old.tla\0" + blob))
    tree = stored("tree", b"040000 modules\0" + inner)
    commit = lib.git("commit-tree", "-m", "old", tree)
    lib.git("tag", "v3.0.0", commit)
    lib.git("push", "-q", str(lib.bare), "v3.0.0")
    for name, dep in ("listed", {}), ("named", {"modules": ["modules/Old.tla"]}):
        p = Project(manyan, base, name, {"lib": {"git": lib.url, "version": "3.0.0", **dep}})
        p.run("-sync")
        check(p.installed() == ["Old.tla"], p.installed())



def ssh_sources(manyan, base):
    """user@host:path and ssh:// sources, over a fake ssh that runs
    git-upload-pack here, and what it is given."""
    base.mkdir()
    lib = Repo(base, "o'lib")
    lib.commit({"Lib.tla": module("Lib")}, "v1.0.0", annotated=True)
    log, fake = base / "argv", base / "fake-ssh"
    # the remote command is the last argument, a line for the server's shell
    fake.write_text(f"""#!/bin/sh
printf '%s\\n' "$@" "$GIT_PROTOCOL" >> '{str(log).replace("'", "'\\''")}'
for last; do :; done
PATH='{ENV["PATH"].replace("'", "'\\''")}' exec sh -c "$last"
""")
    fake.chmod(0o755)
    named = str(fake).replace("'", "'\\''")
    envs = [ENV] + ([SHIM[1]] if SHIM else [])
    for env in envs:
        env.update(GIT_SSH_COMMAND=f"'{named}'", GIT_SSH_VARIANT="ssh")
    try:
        path = str(lib.bare)
        remote = "git-upload-pack '" + path.replace("'", "'\\''") + "'"
        for i, (url, args) in enumerate([(f"git@example.org:{path}", ["git@example.org"]),
                                         (f"ssh://git@example.org:2222{path}", ["-p", "2222", "git@example.org"])]):
            p = Project(manyan, base, f"p{i}", {"lib": {"git": url, "version": "1"}})
            log.write_text("")
            p.run("-lock", says=["locked 1 package"])
            if SHIM:   # each run of ssh, as git's, and MANYAN's after
                asked = ["-o", "SendEnv=GIT_PROTOCOL", *args, remote, "version=2"]
                got = log.read_text().splitlines()
                check(got[:len(asked)] == asked, f"ssh was given {got[:len(asked)]}, not {asked}")
                check("StrictHostKeyChecking=no" not in log.read_text(), "ssh's checks turned off")
            p.run("-sync", says=["installed 1 package"])
            check(p.installed() == ["Lib.tla"], p.installed())
        # a server that takes no GIT_PROTOCOL answers in version 0: a tag's commit,
        # and one that is no ref's, which such a server gives only with all of them
        old = lib.git("rev-parse", "v1.0.0^{commit}")
        lib.commit({"Lib.tla": module("Lib", "One == 1")}, "v1.1.0")
        fake.write_text(fake.read_text().replace("exec sh -c", "unset GIT_PROTOCOL; exec sh -c"))
        for name, dep in [("tagged", {"version": "1.1"}), ("pinned", {"commit": old}), ("absent", {"commit": "0" * 40})]:
            p = Project(manyan, base, name, {"lib": {"git": f"git@example.org:{path}", **dep}})
            if name == "absent":
                p.fails("-sync", says=["has no commit " + "0" * 40])
                continue
            p.run("-sync", says=["installed 1 package"])
            check(p.installed() == ["Lib.tla"], p.installed())
    finally:
        for env in envs:
            del env["GIT_SSH_COMMAND"], env["GIT_SSH_VARIANT"]
    if SHIM:
        p = Project(manyan, base, "none", {"a": {"git": "ssh://git@example.org:22/a/b.git", "version": "1"}})
        had = SHIM[1]["PATH"]
        SHIM[1]["PATH"] = had.split(os.pathsep)[0]   # the stubs alone
        SHIM[1].pop("GIT_SSH", None)
        try:
            p.fails("-sync", says=["SSH needs an ssh program on PATH, or write it https://example.org/a/b"])
        finally:
            SHIM[1]["PATH"] = had


def malformed(manyan, base):
    """A manifest that is not JSON is refused, not repaired."""
    base.mkdir()
    p = Project(manyan, base, "p")
    texts = ['{"tlasm": 1 "dependencies": {}}', '{"tlasm": 1, "dependencies": {},}', '{"tlasm": 1,, "dependencies": {}}',
             '{"tlasm": 1, "x": [1 2]}', '{"tlasm": 0x1}', '{"tlasm": 1, "x": nan}', '{"tlasm": 1, "x": 01}',
             '{"tlasm": 1, "x": "a\\q"}']
    for text in texts:
        (p.dir / "tlasm.json").write_text(text)
        p.fails("-lock", says=["tlasm.json is not valid JSON"])
    (p.dir / "tlasm.json").write_bytes(b'\xef\xbb\xbf{"tlasm": 1}')
    p.fails("-lock", says=["byte order mark"])


def refused(manyan, base):
    """What a manifest cannot make git or the file system do."""
    base.mkdir()
    for url in ["-oProxyCommand=x@host:path", "git@-oProxyCommand=x:path", "git@host:-path", "ssh://-oProxyCommand=x/p",
                "https://host/-p", "ext::sh -c x", "http://host/p", "/local/path", "git://host/p"]:
        p = Project(manyan, base, f"u{len(list(base.iterdir()))}", {"a": {"git": url, "version": "1"}})
        p.fails("-sync", says=["not an https://, ssh:// or user@host:path URL"])
    for i, (dep, says) in enumerate([({"tag": "-x"}, "not a tag"), ({"tag": "v1\r"}, "not a tag"), ({"tag": "v1\f"}, "not a tag"), ({"commit": "-x"}, "not a commit"),
                                     ({"tag": "a", "version": "1"}, "one of"), ({"version": "<2"}, "lower bound"), ({"version": ">1"}, "not a version range")]):
        repo = Repo(base, f"r{i}")
        repo.commit({"A.tla": module("A")}, "v1.0.0")
        p = Project(manyan, base, f"d{i}", {"a": {"git": repo.url, **dep}})
        p.fails("-sync", says=[says])
    repo = Repo(base, "files")
    repo.commit({"A.tla": module("A")}, "v1.0.0")
    os.symlink("A.tla", repo.work / "L.tla")
    repo.commit({}, "v2.0.0")
    for i, (files, says) in enumerate([(["../A.tla"], "not a module's path"), (["-A.tla"], "not a module's path"),
                                       (["/etc/A.tla"], "not a module's path"), (["B.tla"], "is not in"),
                                       (["L.tla"], "not a regular file")]):
        p = Project(manyan, base, f"f{i}", {"a": {"git": repo.url, "version": "2.0.0", "modules": files}})
        p.fails("-sync", says=[says])
    # a package fetched over the network names no local one: here, one of an
    # https URL cannot be made, so the rule is read off the manifest's own check
    # a lock, committed as a manifest is, names a file:// package only where
    # the manifest has a file:// dependency, the one way to reach it
    p = Project(manyan, base, "lockfile", {"a": {"git": "https://example.org/a", "version": "1"}})
    lock = {"tlasm": 1, "requires": p.read("tlasm.json")["dependencies"],
            "packages": {"a": {"git": repo.url, "commit": "0" * 40, "files": ["A.tla"], "hash": "sha256:" + "0" * 64}}}
    (p.dir / "tlasm.lock").write_text(json.dumps(lock))
    p.fails("-sync", says=["tlasm.lock: a is a file:// package"])
    p = Project(manyan, base, "nothing")
    p.run("-sync", status=255, says=["no tlasm.json"])
    p.run("-add", status=255, says=["usage"])


def standard_name(manyan, base):
    """A package's module of a standard name is a file the user supplies."""
    base.mkdir()
    repo = Repo(base, "sets")
    repo.commit({"FiniteSets.tla": "---- MODULE FiniteSets ----\nCardinality(S) == 42\n====\n"}, "v1.0.0")
    p = Project(manyan, base, "p")
    p.run("-add", repo.url)
    (p.dir / "S.tla").write_text(module("S", "ASSUME PrintT(<<Cardinality({1, 2})>>)", "FiniteSets, TLC"))
    (p.dir / "S.cfg").write_text("")
    p.run("S", says=["<<2>>"])
    p.run("-strict", "S", says=["<<42>>"])


# What CommunityModules' operators give through tlasm: those TLC overrides in
# Java and Manyan computes, IOUtils' with -allow-io. A module per line, as
# Graphs and UndirectedGraphs both define IsStronglyConnected.
COMMUNITY_SPECS = {
    "S": (r"""Integers, Sequences, TLC, SequencesExt, FiniteSetsExt, Functions, BagsExt, Bitwise, Combinatorics,
        Graphs, Json, IOUtils, Folds, Statistics""",
          r"""ASSUME PrintT(<<SetToSeq({2, 1}), FoldSet(LAMBDA a, b : a + b, 0, {1, 2}), IsInjective(<<1, 2>>),
                6 & 3, choose(4, 2), ToJson([a |-> 1]), atoi("42")>>)
ASSUME PrintT(<<IsPrefix(<<1>>, <<1, 2>>), IsStronglyConnected([node |-> {1}, edge |-> {}])>>)""",
          ['<<<<1, 2>>, 3, TRUE, 2, 6, "{\\"a\\":1}", 42>>', "<<TRUE, TRUE>>"]),
    "U": ("Integers, TLC, UndirectedGraphs", "ASSUME PrintT(ConnectedComponents([node |-> {1, 2}, edge |-> {}]))", ["{{1}, {2}}"]),
    "I": ("TLC, IOUtils", r"""ASSUME PrintT(IOExec(<<"echo", "hi">>).stdout)""", ['"hi\\n"']),
}


def workspaces(manyan, base):
    """One lock for the members, and a member taken by path as a link."""
    base.mkdir()
    util = Repo(base, "util")
    util.commit({"Util.tla": module("Util", "Twice(x) == 2 * x")}, "v1.0.0")
    util.commit({"Util.tla": module("Util", "Twice(x) == x + x")}, "v1.2.0")
    p = Project(manyan, base, "mono")
    root, specs = p.dir, p.dir / "specs"
    paxos, raft, common = specs / "paxos", specs / "raft", specs / "common"

    def write(d, manifest=None, **files):
        d.mkdir(parents=True, exist_ok=True)
        if manifest is not None:
            (d / "tlasm.json").write_text(json.dumps(manifest))
        for name, text in files.items():
            (d / name.replace("_", ".")).write_text(text)

    top = {"tlasm": 2, "workspace": {"members": ["specs/*"], "exclude": ["specs/draft"]}}
    shared = {"git": util.url, "version": "^1.0.0"}
    paxos_manifest = {"tlasm": 2, "name": "paxos",
                      "dependencies": {"common": {"path": "../common", "version": "^1.0.0"}, "util": shared}}
    raft_manifest = {"tlasm": 1, "name": "raft", "dependencies": {"util": {"git": util.url, "version": ">=1.2.0"}},
                     "models": [{"spec": "Raft.tla"}]}
    write(root, top)
    write(common, {"tlasm": 1, "name": "common", "version": "1.2.0"}, Common_tla=module("Common", "Four == 4"))
    write(paxos, paxos_manifest, Paxos_tla=module("Paxos", "ASSUME PrintT(<<Four, Twice(Four)>>)", "Naturals, TLC, Common, Util"),
          Paxos_cfg="")
    write(raft, raft_manifest, Raft_tla=module("Raft", "VARIABLE x\nInit == x = Twice(1)\nNext == UNCHANGED x", "Naturals, Util"),
          Raft_cfg="INIT Init\nNEXT Next\n")
    write(specs / "draft", {"tlasm": 1, "dependencies": {"nothing": {}}})   # excluded
    write(specs / "notes")                                                    # matched, no manifest

    # from the root: both packages, util at the highest minimum
    p.run("-sync", says=["installed 2 packages", " + common specs/common", " + util v1.2.0"])
    lock = p.read("tlasm.lock")
    check(lock["tlasm"] == 2 and list(lock["members"]) == ["specs/paxos", "specs/raft"] and lock["requires"] == {}, lock)
    check(lock["packages"]["common"] == {"path": "specs/common", "version": "1.2.0", "files": ["Common.tla"],
                                         "hash": sha(common, ["Common.tla"])}, lock["packages"]["common"])
    link = root / "tlasm_modules/Common.tla"
    linked = link.is_symlink()   # on Windows it may be a copy
    check(linked or sys.platform in ("cygwin", "win32"), "the member is not linked")
    check(os.readlink(link) == "../specs/common/Common.tla" if linked else link.read_bytes() == (common / "Common.tla").read_bytes(),
          "the member's link")
    check(not (root / "tlasm_modules/Util.tla").is_symlink() and p.installed() == ["Common.tla", "Util.tla"], "installed")

    # from a member: the same project, and no lock of its own
    before = (root / "tlasm.lock").read_bytes()
    p.run("-sync", cwd=paxos, says=["2 packages up to date"])
    p.run("-lock", "-locked", cwd=raft, says=["up to date"])
    check(not (paxos / "tlasm.lock").exists() and not (paxos / "tlasm_modules").exists(), "a member's own")
    (root / "tlasm.lock").unlink()
    p.run("-lock", cwd=raft, says=["locked 2 packages"])
    check((root / "tlasm.lock").read_bytes() == before, "the lock is not stable")
    p.run("Paxos", cwd=paxos, says=["<<4, 8>>"])
    p.run("-test", says=["ok    specs/raft/Raft.tla", "1 model, 0 failed"])

    # an edit of the member is read at once through a link, and locked by the next sync
    (common / "Common.tla").write_text(module("Common", "Four == 5"))
    p.run("Paxos", cwd=paxos, says=["<<5, 10>>" if linked else "<<4, 8>>"])
    p.fails("-lock", "-locked", says=["out of date"])
    p.fails("-sync", "-frozen", says=["do not have tlasm.lock's hash"])
    p.run("-sync", cwd=paxos, says=["installed 2 packages"] + ([] if linked else ["copied tlasm_modules", "run manyan -sync after editing specs/common"]))
    p.run("Paxos", cwd=paxos, says=["<<5, 10>>"])
    check(p.read("tlasm.lock")["packages"]["common"]["hash"] == sha(common, ["Common.tla"]), "the new hash")
    p.run("-sync", "-locked", says=["up to date"])
    if linked:
        link.unlink()
        link.write_text((common / "Common.tla").read_text())   # a copy where a link belongs
        p.run("-sync", says=["installed 2 packages"])
        check(link.is_symlink(), "the link is back")

    # -add and -remove edit the manifest of where they run
    top_text, paxos_text = (root / "tlasm.json").read_text(), (paxos / "tlasm.json").read_text()
    p.run("-add", "../common", cwd=raft)
    got = json.loads((raft / "tlasm.json").read_text())
    check(got["tlasm"] == 2 and got["dependencies"]["common"] == {"path": "../common", "version": "^1.2.0"}, got)
    p.run("-remove", "common", cwd=raft)
    check("common" not in json.loads((raft / "tlasm.json").read_text())["dependencies"], "-remove")
    check((root / "tlasm.json").read_text() == top_text and (paxos / "tlasm.json").read_text() == paxos_text, "another's manifest")

    # what is refused changes nothing
    def refused(d, manifest, says):
        had = (d / "tlasm.json").read_text()
        write(d, manifest)
        p.fails("-sync", says=[says])
        (d / "tlasm.json").write_text(had)

    def with_common(**dep):
        return {**paxos_manifest, "dependencies": {"common": dep}}

    refused(paxos, with_common(path="../common", version="^2.0.0"),
            "member specs/paxos requires version ^2.0.0 of common, which is 1.2.0")
    refused(paxos, with_common(path="../draft"), "../draft is not a member of the workspace")
    refused(paxos, with_common(path="../common", tag="v1"), 'common takes "path", with "version" if wanted')
    refused(paxos, {**paxos_manifest, "tlasm": 1}, 'a path dependency needs "tlasm": 2')
    refused(raft, {**raft_manifest, "dependencies": {"common": {"git": util.url, "version": "^1.0.0"}}},
            "conflicting requirements for common:")
    refused(raft, {**raft_manifest, "workspace": {"members": []}}, 'a workspace member cannot have a "workspace"')
    refused(root, {**top, "tlasm": 1}, 'a "workspace" needs "tlasm": 2')
    refused(root, {**top, "workspace": {"members": ["specs/none"]}}, "workspace member specs/none has no tlasm.json")
    refused(root, {**top, "workspace": {"members": ["../x"]}}, "not a path under the root")
    (raft / "tlasm.lock").write_text("{}")
    p.fails("-sync", says=["specs/raft/tlasm.lock: a workspace has one lock, at its root"])
    (raft / "tlasm.lock").unlink()
    # "modules" of a member taken by path: the lock stays current
    (common / "More.tla").write_text(module("More", "Five == 5"))
    had = (paxos / "tlasm.json").read_text()
    write(paxos, with_common(path="../common", modules=["Common.tla"]))
    p.run("-sync", says=["installed"])
    check(p.read("tlasm.lock")["packages"]["common"]["files"] == ["Common.tla"], "the modules taken")
    p.run("-sync", "-locked", says=["up to date"])
    raft_had = (raft / "tlasm.json").read_text()
    write(raft, {**raft_manifest, "tlasm": 2, "dependencies": {"common": {"path": "../common", "modules": ["More.tla"]}}})
    p.fails("-sync", says=["conflicting requirements for common:", "member specs/paxos requires the member specs/common"])
    (raft / "tlasm.json").write_text(raft_had)
    (paxos / "tlasm.json").write_text(had)

    # "*" is the one wildcard, and never a leading "."
    write(specs / ".hidden", {"tlasm": 1, "workspace": {}})
    write(root, {**top, "workspace": {"members": ["specs/*", "spec?/paxos"]}})
    p.fails("-sync", says=["workspace member spec?/paxos has no tlasm.json"])

    # each "*" takes any length, from the last back; many take no longer (#1557)
    write(specs / ("a" * 30))
    stars = ["specs/p*o*s", "specs/r*a*t", "specs/com*o*", "specs/" + "*a" * 30 + "*b"]
    write(root, {**top, "workspace": {"members": stars}})
    p.run("-lock")
    check(list(p.read("tlasm.lock")["members"]) == ["specs/paxos", "specs/raft"], p.read("tlasm.lock"))
    (root / "tlasm.json").write_text(top_text)

    # a package that becomes a workspace's root locks as one
    grown = Project(manyan, base, "grown", {})
    grown.run("-sync")
    check(grown.read("tlasm.lock")["tlasm"] == 1, "a package's lock")
    (grown.dir / "tlasm.json").write_text(json.dumps({"tlasm": 2, "workspace": {"members": []}}))
    grown.run("-lock")
    check(grown.read("tlasm.lock")["tlasm"] == 2, "the workspace's lock")

    alone = Project(manyan, base, "alone")
    (alone.dir / "tlasm.json").write_text(json.dumps({"tlasm": 2, "dependencies": {"common": {"path": "../common"}}}))
    alone.fails("-sync", says=["a path dependency needs a workspace"])


def lock_without_packages(manyan, base):
    """A lock with no package for what it requires removes nothing (#1508)."""
    base.mkdir()
    a, b = Repo(base, "a"), Repo(base, "b")
    a.commit({"A.tla": module("A")}, "v1.0.0")
    b.commit({"B.tla": module("B")}, "v1.0.0")
    p = Project(manyan, base, "p")
    (p.dir / "tlasm.json").write_text(json.dumps({"tlasm": 1, "dependencies": {"a": {"git": a.url, "version": "1"}},
                                                  "devDependencies": {"b": {"git": b.url, "version": "1"}}}))
    p.run("-sync")
    lock = p.read("tlasm.lock")
    had = lock["packages"]
    for packages, missing in [({}, "a"), ([], "a"), (None, "a"), ({"b": had["b"]}, "a"), ({"a": had["a"]}, "b")]:
        (p.dir / "tlasm.lock").write_text(json.dumps({**lock, "packages": packages}))
        for args in (["-sync"], ["-sync", "-locked"], ["-sync", "-frozen"], ["-lock"], ["-lock", "-locked"]):
            p.fails(*args, says=[f"tlasm.lock: no package for {missing}, which it requires"])
    check(p.installed() == ["A.tla", "B.tla"], p.installed())

    # a workspace's member requires in the lock's "members"
    p = Project(manyan, base, "ws")
    (p.dir / "tlasm.json").write_text(json.dumps({"tlasm": 2, "workspace": {"members": ["m"]}}))
    (p.dir / "m").mkdir()
    (p.dir / "m" / "tlasm.json").write_text(json.dumps({"tlasm": 1, "dependencies": {"a": {"git": a.url, "version": "1"}},
                                                        "devDependencies": {"b": {"git": b.url, "version": "1"}}}))
    p.run("-sync")
    lock = p.read("tlasm.lock")
    had = lock["packages"]
    for packages, missing in [({}, "a"), ({"a": had["a"]}, "b")]:
        (p.dir / "tlasm.lock").write_text(json.dumps({**lock, "packages": packages}))
        for args in (["-sync"], ["-sync", "-locked"], ["-sync", "-frozen"], ["-lock"], ["-lock", "-locked"]):
            p.fails(*args, says=[f"tlasm.lock: no package for {missing}, which it requires"])
    check(p.installed() == ["A.tla", "B.tla"], p.installed())


# What a manifest or a lock with a value of the wrong type gets: C's answers.
NOT_OBJECT = '"dependencies" is not an object'
TAKES = 'takes "git" and one of "version", "tag" and "commit"'
WORKSPACE = '"workspace" takes a "members" array, and an "exclude" one if wanted'
NOT_PATH = '"workspace" lists what is not a path under the root'
NO_MODULE = "gives no module"
LIB = ("dependencies", "lib")
A = ("dependencies", "a")
WRONG_TYPES = [
    # project, file, keys, value, what is said, or None to check the lock is kept
    ("plain", "tlasm.json", (), None, "tlasm.json is not a JSON object"),
    ("plain", "tlasm.json", (), [], "tlasm.json is not a JSON object"),
    ("plain", "tlasm.json", ("tlasm",), "x", 'tlasm.json has no "tlasm": 1'),
    ("plain", "tlasm.json", ("tlasm",), 1.5, "tlasm.json is of tlasm 1.5, newer than"),
    ("plain", "tlasm.json", ("dependencies",), None, NOT_OBJECT),
    ("plain", "tlasm.json", ("dependencies",), [], NOT_OBJECT),
    ("plain", "tlasm.json", ("dependencies",), "x", NOT_OBJECT),
    ("plain", "tlasm.json", ("devDependencies",), None, '"devDependencies" is not an object'),
    ("plain", "tlasm.json", LIB, None, TAKES),
    ("plain", "tlasm.json", LIB, "x", TAKES),
    ("plain", "tlasm.json", (*LIB, "git"), 1, TAKES),
    ("plain", "tlasm.json", (*LIB, "version"), 1, TAKES),
    ("plain", "tlasm.json", (*LIB, "version"), None, TAKES),
    ("plain", "tlasm.json", (*LIB, "commit"), 1, TAKES),
    ("plain", "tlasm.json", (*LIB, "modules"), None, NO_MODULE),
    ("plain", "tlasm.json", (*LIB, "modules"), "x", NO_MODULE),
    ("plain", "tlasm.json", (*LIB, "modules"), [1], "not a module's path"),
    ("plain", "tlasm.json", (*LIB, "path"), None, 'a path dependency needs "tlasm": 2'),
    ("plain", "tlasm.json", ("workspace",), None, 'a "workspace" needs "tlasm": 2'),
    ("plain", "tlasm.json", ("name",), 1, "up to date"),
    ("plain", "tlasm.json", ("version",), [], "up to date"),
    ("ws", "tlasm.json", ("workspace",), None, WORKSPACE),
    ("ws", "tlasm.json", ("workspace", "members"), "x", WORKSPACE),
    ("ws", "tlasm.json", ("workspace", "members"), [1], NOT_PATH),
    ("ws", "tlasm.json", ("workspace", "exclude"), "x", WORKSPACE),
    ("ws", "tlasm.json", ("workspace", "exclude"), [1], NOT_PATH),
    ("ws", "tlasm.json", ("dependencies",), None, NOT_OBJECT),
    ("ws", "m/tlasm.json", (), None, "m/tlasm.json is not a JSON object"),
    ("ws", "m/tlasm.json", ("dependencies",), None, "member m: " + NOT_OBJECT),
    ("ws", "m/tlasm.json", ("dependencies",), "x", "member m: " + NOT_OBJECT),
    ("ws", "m/tlasm.json", ("dependencies",), ["x"], "member m: " + NOT_OBJECT),
    ("ws", "m/tlasm.json", ("devDependencies",), "x", 'member m: "devDependencies" is not an object'),
    ("ws", "m/tlasm.json", ("workspace",), {}, 'a workspace member cannot have a "workspace"'),
    ("paths", "b/tlasm.json", (*A, "path"), 1, 'a takes "path", with "version" if wanted'),
    ("paths", "b/tlasm.json", (*A, "version"), 1, '"version" is not a string'),
    ("paths", "b/tlasm.json", (*A, "modules"), None, NO_MODULE),
    ("paths", "a/tlasm.json", ("version",), 1, "requires version ^1.0.0 of a, which is not given"),
    ("paths", "a/tlasm.json", ("files",), "x", '"files" lists what is not a module\'s'),
    ("paths", "a/tlasm.json", ("files",), [1], '"files" lists what is not a module\'s'),
    ("plain", "tlasm.lock", (), None, "tlasm.lock is not a JSON object"),
    ("plain", "tlasm.lock", ("packages", "lib"), None, "a bad entry for lib"),
    ("plain", "tlasm.lock", ("packages", "lib", "files"), "x", "a bad entry for lib"),
    ("plain", "tlasm.lock", ("packages", "lib", "files"), [1], "not a file's path"),
    ("plain", "tlasm.lock", ("packages", "lib", "tag"), 1, "tlasm.lock: a bad entry for lib"),   # F12
    ("plain", "tlasm.lock", ("packages", "lib", "path"), 1, "up to date"),
    ("paths", "tlasm.lock", ("packages", "a", "path"), 1, "a bad entry for a"),
    ("paths", "tlasm.lock", ("packages", "a", "version"), 1, "a bad entry for a"),
]


def wrong_types(manyan, base):
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib")}, "v1.0.0")
    dep = {"lib": {"git": lib.url, "version": "1"}}
    fixtures = {
        "plain": {"tlasm.json": {"tlasm": 1, "dependencies": dep, "devDependencies": {}}},
        "ws": {"tlasm.json": {"tlasm": 2, "workspace": {"members": ["m"], "exclude": []}},
               "m/tlasm.json": {"tlasm": 2, "name": "m", "version": "1.0.0", "dependencies": dep}},
        "paths": {"tlasm.json": {"tlasm": 2, "workspace": {"members": ["a", "b"]}},
                  "a/tlasm.json": {"tlasm": 1, "name": "a", "version": "1.0.0"},
                  "b/tlasm.json": {"tlasm": 2, "name": "b", "dependencies": {"a": {"path": "../a", "version": "^1.0.0"}}}},
    }
    for name, manifests in fixtures.items():
        p = Project(manyan, base, name)
        for path, manifest in manifests.items():
            (p.dir / path).parent.mkdir(exist_ok=True)
            (p.dir / path).write_text(json.dumps(manifest))
            if "/" in path:
                member = path.split("/")[0]
                if name == "paths":
                    (p.dir / member / f"{member.upper()}.tla").write_text(module(member.upper()))
        p.run("-sync")
    for i, (name, file, keys, value, says) in enumerate(WRONG_TYPES):
        p = Project(manyan, base, f"c{i}")
        shutil.copytree(base / name, p.dir, symlinks=True, dirs_exist_ok=True)
        if keys:
            whole = json.loads((p.dir / file).read_text())
            table = whole
            for key in keys[:-1]:
                table = table[key]
            table[keys[-1]] = value
        else:
            whole = value
        (p.dir / file).write_text(json.dumps(whole))
        lock = file == "tlasm.lock"
        for args in (["-sync", "-frozen"], ["-sync"]) if lock else (["-sync"],):
            if says is None:   # -frozen goes by the files' hash (docs: Out of date)
                if "-frozen" in args:
                    had = contents(p.dir / "tlasm.lock")
                    p.run(*args)
                    check(contents(p.dir / "tlasm.lock") == had, f"{args}: the lock written")
            elif says == "up to date":
                p.run(*args, says=[says])
            else:
                p.fails(*args, says=[says])


def real_sshd(manyan, base):
    """ssh:// sources from an sshd of the test's own on 127.0.0.1, its keys
    thrown away after, with the host key checked. --sshd runs it."""
    path = os.environ.get("PATH", "") + os.pathsep + "/usr/sbin"
    sshd, keygen = shutil.which("sshd", path=path), shutil.which("ssh-keygen")
    if not sshd or not keygen or not shutil.which("ssh"):
        print("tlasm.py: real_sshd skipped: no sshd, ssh or ssh-keygen")
        return
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib")}, "v1.0.0", annotated=True)
    old = lib.git("rev-parse", "v1.0.0^{commit}")
    lib.commit({"Lib.tla": module("Lib", "One == 1")}, "v1.1.0")   # not what "1" takes
    for key in ("host", "user", "other"):
        subprocess.run([keygen, "-q", "-t", "ed25519", "-N", "", "-f", str(base / key)], check=True)
    (base / "authorized_keys").write_bytes((base / "user.pub").read_bytes())
    envs = [ENV] + ([SHIM[1]] if SHIM else [])
    # a server that takes GIT_PROTOCOL answers in version 2, one that does not in 0
    for accept in (True, False):
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]
        (base / "sshd_config").write_text(
            f"Port {port}\nListenAddress 127.0.0.1\nHostKey {base}/host\nPidFile {base}/sshd.pid\n"
            f"AuthorizedKeysFile {base}/authorized_keys\nStrictModes no\nPasswordAuthentication no\n"
            + ("AcceptEnv GIT_PROTOCOL\n" if accept else ""))
        (base / "ssh_config").write_text(
            f"IdentityFile {base}/user\nIdentitiesOnly yes\nIdentityAgent none\nBatchMode yes\n"
            f"StrictHostKeyChecking yes\nUserKnownHostsFile {base}/known_hosts\nGlobalKnownHostsFile /dev/null\n")
        server = subprocess.Popen([sshd, "-D", "-e", "-f", str(base / "sshd_config")],
                                  stdout=subprocess.DEVNULL, stderr=(base / "sshd.log").open("w"))
        try:
            for _ in range(100):
                check(server.poll() is None, "sshd: " + (base / "sshd.log").read_text())
                try:
                    socket.create_connection(("127.0.0.1", port), timeout=1).close()
                    break
                except OSError:
                    time.sleep(0.1)
            for env in envs:
                env.update(GIT_SSH_COMMAND=f"ssh -F '{base}/ssh_config'", GIT_SSH_VARIANT="ssh")
            url = f"ssh://{getpass.getuser()}@127.0.0.1:{port}{lib.bare}"
            # a host whose key is another is refused
            (base / "known_hosts").write_text(f"[127.0.0.1]:{port} {(base / 'other.pub').read_text()}")
            p = Project(manyan, base, f"refused{int(accept)}", {"lib": {"git": url, "version": "1"}})
            p.fails("-sync", says=["Host key verification failed"])
            (base / "known_hosts").write_text(f"[127.0.0.1]:{port} {(base / 'host.pub').read_text()}")
            for name, dep in [("ranged", {"version": "1"}), ("tagged", {"tag": "v1.0.0"}), ("pinned", {"commit": old})]:
                p = Project(manyan, base, f"{name}{int(accept)}", {"lib": {"git": url, **dep}})
                p.run("-sync", says=["installed 1 package"])
                check(p.installed() == ["Lib.tla"], p.installed())
                check(p.read("tlasm.lock")["packages"]["lib"]["commit"] == old, f"{name}: the commit locked")
        finally:
            for env in envs:
                env.pop("GIT_SSH_COMMAND", None), env.pop("GIT_SSH_VARIANT", None)
            server.kill()
            server.wait()


def own_modules(manyan, base):
    """A model that lies apart from the package's modules finds them (#1590):
    listed by "modules", else in modules/, else in its root."""
    base.mkdir()
    for name, at, more in [("listed", "src/A.tla", {"modules": ["src/A.tla"]}), ("modules", "modules/A.tla", {}), ("root", "A.tla", {})]:
        p = Project(manyan, base, name)
        (p.dir / "tests").mkdir()
        (p.dir / at).parent.mkdir(exist_ok=True)
        (p.dir / at).write_text(module("A", "One == 1"))
        (p.dir / "tests" / "T.tla").write_text(module("T", "VARIABLE x\nInit == x = One\nNext == UNCHANGED x", extends="Naturals, A"))
        (p.dir / "tests" / "T.cfg").write_text("INIT Init\nNEXT Next\n")
        (p.dir / "tlasm.json").write_text(json.dumps({"tlasm": 1, "name": "pkg", "models": [{"spec": "tests/T.tla"}], **more}))
        p.run("-test", says=["tlasm: 1 model, 0 failed"])


def forge(manyan, base):
    """github.com and gitlab.com are read over https, the ref advertisement and
    archives of a commit, with no git; a directory stands in for both."""
    if SHIM:
        return
    base.mkdir()
    web, tools = base / "web", base / "bin"
    tools.mkdir()
    for tool in ("curl", "tar", "gzip", "rm"):   # all a Manyan built without the libraries runs
        os.symlink(shutil.which(tool), tools / tool)
    lib, mods, crlf, link = Repo(base, "lib"), Repo(base, "mods"), Repo(base, "crlf"), Repo(base, "link")
    os.symlink("/dev/zero", link.work / ".gitattributes")   # read, it would never end (#1658)
    outward = link.commit({"Link.tla": module("Link")}, "v1.0.0")
    old = lib.commit({"Lib.tla": module("Lib")}, "v1.0.0")
    new = lib.commit({"Lib.tla": module("Lib", "New == 1")}, "v1.1.0", annotated=True)
    head = mods.commit({"modules/Mod.tla": module("Mod"), "Root.tla": module("Root")})
    marked = crlf.commit({"Crlf.tla": module("Crlf"), "sub/.gitattributes": "*.tla export-subst\n"}, "v1.0.0")

    # a .gitattributes that is a link is not read, as git reads none
    linked = Repo(base, "linked")
    (linked.work / ".gitattributes").symlink_to("attrs")
    pointed = linked.commit({"Linked.tla": module("Linked"), "attrs": "*.tla export-subst\n"}, "v1.0.0")
    # attributes that leave a module out of the archive, and themselves
    hid, deep = Repo(base, "hid"), Repo(base, "deep")
    hiding = ".gitattributes export-ignore\n%s export-ignore\n"
    two = {"modules/A.tla": module("A"), "modules/B.tla": module("B")}
    hidden = [("o/hid", hid, hid.commit({**two, ".gitattributes": hiding % "modules/B.tla"}, "v1.0.0")),
              ("o/deep", deep, deep.commit({**two, "modules/.gitattributes": hiding % "B.tla"}, "v1.0.0"))]
    # in a directory whose name a URL would misread, which the host is not asked about
    odd = Repo(base, "odd")
    hidden.append(("o/odd", odd, odd.commit({**two, "a#b/X.jar": "$Format:%H$\n",
                                             "a#b/.gitattributes": ".gitattributes export-ignore\nX.jar export-subst\n",
                                             "tlasm.json": json.dumps({"tlasm": 1, "files": ["a#b/X.jar"]})}, "v1.0.0")))

    def publish(host, path, repo, commits):
        refs = web / host / f"{path}.git" / "info" / "refs"
        refs.parent.mkdir(parents=True, exist_ok=True)
        repo.git("--git-dir", str(repo.bare), "symbolic-ref", "HEAD", "refs/heads/main")
        refs.write_bytes(subprocess.run(["git", "upload-pack", "--advertise-refs", str(repo.bare)], env=ENV, check=True, capture_output=True).stdout)
        name = path.split("/")[-1]
        for commit in commits:
            gitlab = host == "gitlab.com"
            archive = web / host / path / ("-/archive/" + commit if gitlab else "archive") / f"{name}-{commit}.tar.gz"
            if not gitlab:
                archive = archive.with_name(f"{commit}.tar.gz")
            archive.parent.mkdir(parents=True, exist_ok=True)
            repo.git("--git-dir", str(repo.bare), "archive", "--format=tar.gz", f"--prefix={name}-{commit}/", "-o", str(archive), commit)
            # a commit's files as they are, which no attribute leaves out
            raw = web / host / path / ("-/raw" if gitlab else "raw") / commit
            for file in repo.git("--git-dir", str(repo.bare), "ls-tree", "-r", "--name-only", commit).split():
                if file.endswith(".gitattributes"):
                    (raw / file).parent.mkdir(parents=True, exist_ok=True)
                    (raw / file).write_text(repo.git("--git-dir", str(repo.bare), "show", f"{commit}:{file}"))

    publish("github.com", "o/lib", lib, [old, new])
    publish("gitlab.com", "g/sub/mods", mods, [head])
    publish("github.com", "o/crlf", crlf, [marked])
    publish("github.com", "o/linked", linked, [pointed])
    # a filter (git-lfs's) may make the host's archive hold other bytes than the commit
    lfs = Repo(base, "lfs")
    publish("github.com", "o/lfs", lfs, [lfs.commit({"Lfs.tla": module("Lfs"), ".gitattributes": "*.tla filter=lfs\n"}, "v1.0.0")])
    # an archive that is a plain tar, not the .tar.gz asked for
    bare = Repo(base, "bare")
    tagged = bare.commit({"Bare.tla": module("Bare")}, "v1.0.0")
    publish("github.com", "o/bare", bare, [tagged])
    archive = web / "github.com" / "o/bare" / "archive" / f"{tagged}.tar.gz"
    archive.write_bytes(gzip.decompress(archive.read_bytes()))
    for path, repo, commit in hidden:
        publish("github.com", path, repo, [commit])
    publish("github.com", "o/link", link, [outward])
    # an archive cut between two entries, in a whole gzip stream
    cut = Repo(base, "cut")
    short = cut.commit({"A.tla": module("A"), "B.tla": module("B")}, "v1.0.0")
    publish("github.com", "o/cut", cut, [short])
    archive = web / "github.com/o/cut/archive" / f"{short}.tar.gz"
    with tarfile.open(archive) as tar:
        last = tar.getmembers()[-1].offset
    archive.write_bytes(gzip.compress(gzip.decompress(archive.read_bytes())[:last]))
    env = {**ENV, "MANYAN_TLASM_FORGE": f"file://{web}", "PATH": str(tools)}

    def run(p, *args, status=0, says=()):
        r = subprocess.run([manyan, *args], cwd=p.dir, env=env, capture_output=True, text=True, timeout=600)
        out = r.stdout + r.stderr
        check(r.returncode == status, f"{args}: exit {r.returncode}, not {status}:\n{out}")
        for text in says:
            check(text in out, f"{args}: no {text!r} in:\n{out}")

    # with git there, it is still not run for what the archive serves
    spy = base / "spy"
    spy.mkdir()
    for tool in tools.iterdir():
        os.symlink(tool.resolve(), spy / tool.name)
    (spy / "git").write_text(f"#!/bin/sh\necho run >> '{base}/git.log'\nexit 1\n")
    (spy / "git").chmod(0o755)
    env["PATH"] = str(spy)
    s = Project(manyan, base, "spied", {})
    run(s, "-add", "https://github.com/o/lib", says=["installed 1 package"])
    check(not (base / "git.log").exists(), "git was run")
    env["PATH"] = str(tools)

    p = Project(manyan, base, "p", {})
    run(p, "-add", "https://github.com/o/lib", says=["installed 1 package"])
    run(p, "-add", "https://gitlab.com/g/sub/mods.git", says=["installed 2 packages"])
    check(p.installed() == ["Lib.tla", "Mod.tla"], p.installed())
    packages = p.read("tlasm.lock")["packages"]
    check((packages["lib"]["commit"], packages["mods"]["commit"]) == (new, head), packages)
    check(p.read("tlasm.json")["dependencies"]["mods"]["commit"] == head, "with no tag, HEAD's commit")
    shutil.rmtree(p.dir / "tlasm_modules")
    run(p, "-sync", "-frozen", says=["installed 2 packages"])
    # the lock's hash is the one git reads for the same commit
    other = Project(manyan, base, "git", {"lib": {"git": lib.url, "version": "^1.1.0"}})   # the least a range takes
    other.run("-sync")
    check(other.read("tlasm.lock")["packages"]["lib"]["hash"] == packages["lib"]["hash"], "the archive's hash")
    lock = p.read("tlasm.lock")
    lock["packages"]["lib"]["hash"] = "sha256:" + "0" * 64
    (p.dir / "tlasm.lock").write_text(json.dumps(lock))
    shutil.rmtree(p.dir / "tlasm_modules")
    run(p, "-sync", status=255, says=["do not have tlasm.lock's hash"])

    q = Project(manyan, base, "cut", {"cut": {"git": "https://github.com/o/cut", "version": "^1.0.0"}})
    run(q, "-sync", status=255, says=["https://github.com/o/cut needs git, which is not on PATH"])
    q = Project(manyan, base, "linked", {})
    run(q, "-add", "https://github.com/o/linked", says=["installed 1 package"])
    # both transports install what the commit holds, whatever its attributes
    # leave out of an archive
    for path, repo, commit in hidden:
        name, url = path.split("/")[1], f"https://github.com/{path}"
        over = Project(manyan, base, f"{name}-https", {name: {"git": url, "version": "^1.0.0"}})
        run(over, "-sync", status=255, says=[f"{url} needs git, which is not on PATH"])
        there = {**env, "PATH": os.environ["PATH"], "GIT_CONFIG_COUNT": "1",
                 "GIT_CONFIG_KEY_0": f"url.{repo.url}.insteadOf", "GIT_CONFIG_VALUE_0": url}
        r = subprocess.run([manyan, "-sync"], cwd=over.dir, env=there, capture_output=True, text=True, timeout=600)
        check(r.returncode == 0, f"{name}: -sync: exit {r.returncode}:\n{r.stdout}{r.stderr}")
        direct = Project(manyan, base, f"{name}-git", {name: {"git": repo.url, "version": "^1.0.0"}})
        direct.run("-sync")
        check(over.installed() == direct.installed() == ["A.tla", "B.tla"], (over.installed(), direct.installed()))
        hashes = [p.read("tlasm.lock")["packages"][name]["hash"] for p in (over, direct)]
        check(hashes[0] == hashes[1], f"{name}: the two hashes: {hashes}")

    # what only git can read needs it: another host, ssh, attributes that
    # change what an archive holds, and a link out of one
    for i, url in enumerate(["https://example.org/o/lib.git", "git@github.com:o/lib.git", "https://github.com/o/crlf", "https://github.com/o/none", "https://github.com/o/link", "https://github.com/o/lfs", "https://github.com/o/bare"]):
        q = Project(manyan, base, f"q{i}", {"lib" if "crlf" not in url else "crlf": {"git": url, "version": "^1.0.0"}})
        run(q, "-sync", status=255, says=[f"{url} needs git, which is not on PATH"])


def community(p, installed_of):
    check(set(installed_of) <= set(p.installed()) and "SequencesExt.tla" in installed_of, p.installed())
    for name, (extends, body, says) in COMMUNITY_SPECS.items():
        (p.dir / f"{name}.tla").write_text(module(name, body, extends))
        (p.dir / f"{name}.cfg").write_text("")
        if name == "I":   # a program run takes -allow-io
            p.run(name, status=10, says=["only with -allow-io"])
            p.run("-allow-io", name, says=says)
        else:
            p.run(name, says=says)
    # every module parses and checks its levels, but the theorem modules,
    # which want the TLAPS library's
    for name in p.installed():
        name = name[:-4]
        (p.dir / f"L_{name}.tla").write_text(module(f"L_{name}", extends=name))
        out = subprocess.run([p.manyan, "-lint", f"L_{name}"], cwd=p.dir, capture_output=True, text=True)
        theorems = name.endswith(("Theorems", "_proofs")) and "Cannot find source file for module" in out.stdout
        check(out.returncode == 0 or theorems, f"-lint of CommunityModules' {name}:\n{out.stdout}")


def community_local(manyan, base, files):
    """CommunityModules as its repository lays it out, from files."""
    base.mkdir()
    repo = Repo(base, "CommunityModules")
    tree = {f"modules/{f.name}": f.read_text() for f in sorted(Path(files).glob("*.tla"))}
    repo.commit({**tree, "README.md": "x\n", "tests/T.tla": module("T")}, "202501010000")
    repo.commit({}, NET_TAG)
    p = Project(manyan, base, "p")
    p.run("-add", repo.url, says=[f"CommunityModules {NET_TAG}"])
    check(p.read("tlasm.json")["dependencies"]["CommunityModules"]["version"] == f">={NET_TAG}", "a date tag's range")
    community(p, [Path(f).name for f in tree])


def community_net(manyan, base):
    base.mkdir()
    p = Project(manyan, base, "p")
    url = "https://github.com/tlaplus/CommunityModules"
    p.run("-add", f"{url}@{NET_TAG}", says=[f"CommunityModules {NET_TAG}"])
    community(p, p.installed())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("manyan")
    ap.add_argument("--impl", choices=["c", *SHIMS], default="c")
    ap.add_argument("--only", action="append", help="run this test (repeatable)")
    ap.add_argument("--community")
    ap.add_argument("--net", action="store_true")
    ap.add_argument("--sshd", action="store_true")
    args = ap.parse_args()
    manyan = str(Path(args.manyan).resolve())
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp).resolve()
        standard_example(tmp)
        if args.impl != "c":
            use_shim(args.impl, tmp)
        tests = [packages, sync, recased, at_once, unreadable, rewrite_keeps, format_refusals, tag_and_range, undeletable, linked_modules, shared_name, failed_rename, numbers, full_disk, failed_sync, interrupted_sync, emptied_lock, failed_read, locked_tag, unknown_fields, pinned_order, kept_link_and_mode, written_form, malformed, refused, standard_name, models, dev_dependencies, package_files, installed_record, other_hands, ssh_sources, lock_without_packages, workspaces, wrong_types, own_modules, forge]
        unknown = set(args.only or []) - {t.__name__ for t in tests}
        check(not unknown, f"no test {' '.join(sorted(unknown))}: there are {' '.join(t.__name__ for t in tests)}")
        for test in tests:
            if not args.only or test.__name__ in args.only:
                test(manyan, tmp / test.__name__)
        if args.community:
            community_local(manyan, tmp / "community", args.community)
        if args.sshd:
            real_sshd(manyan, tmp / "sshd")
        if args.net:
            community_net(manyan, tmp / "net")
    check(tlasm_trace.check(manyan), "a command breaks the design, specs/tlasm")
    print("tlasm.py: passed")


if __name__ == "__main__":
    main()
