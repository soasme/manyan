"""The TLA+ spec manager, manyan -add, -remove, -lock and -sync (docs/tlasm.md),
on git repositories made here and reached by file://.

usage: tlasm.py MANYAN [--community DIR] [--net]

With --community, also CommunityModules, from the module files in DIR.
With --net, also CommunityModules from GitHub at its tag NET_TAG: the one
test that needs the network, so not part of `make test`.
"""
import argparse
import hashlib
import json
import os
import platform
import re
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NET_TAG = "202611060952"
ENV = dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
           GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@example.org",
           GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@example.org")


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

    def commit(self, files, /, tag=None, deps=None, annotated=False, **manifest):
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
        p = subprocess.run([self.manyan, *args], cwd=cwd or self.dir, env=ENV, capture_output=True, text=True,
                           preexec_fn=cap if limit else None)
        out = p.stdout + p.stderr
        check(p.returncode == status, f"{args}: exit {p.returncode}, not {status}:\n{out}")
        for s in says:
            check(s in out, f"{args}: no {s!r} in:\n{out}")
        return out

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
                             ("Stray.tla", module("Stray"), "removed tlasm_modules/Stray.tla"),
                             ("Lib.tla", None, "1 package")]:
        f = p.dir / "tlasm_modules" / path
        f.unlink() if text is None else f.write_text(text)
        p.run("-sync", says=[says])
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
    p.run("-lock", status=255, says=["tlasm.json is not a JSON object"])


def undeletable(manyan, base):
    """A module file that cannot be removed fails the command, which changes nothing."""
    base.mkdir()
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib")}, "v1.0.0")
    p = Project(manyan, base, "p", {"lib": {"git": lib.url, "version": "^1.0.0"}})
    p.run("-sync")
    modules = p.dir / "tlasm_modules"
    (modules / "Stray.tla").write_text(module("Stray"))
    modules.chmod(0o555)
    if os.access(modules, os.W_OK):   # root removes it
        modules.chmod(0o755)
        return
    p.fails("-sync", says=["cannot remove tlasm_modules/Stray.tla"])
    p.fails("-remove", "lib", says=["cannot remove tlasm_modules/"])
    modules.chmod(0o755)


    # a directory named as a module, which cannot be removed or replaced: nothing is installed (#636)
    lib.commit({"Lib.tla": module("Lib"), "More.tla": module("More")}, "v1.1.0")
    for name, says in ("Old.tla", "cannot remove tlasm_modules/Old.tla"), ("More.tla", "cannot write tlasm_modules/More.tla"):
        (modules / name).mkdir()
        (modules / name / "f").write_text("")
        p.fails("-add", lib.url + "@v1.1.0", says=[says])
        check(not (modules / "More.tla").is_file(), "More.tla installed by a failed -add")
        (modules / name / "f").unlink()
        (modules / name).rmdir()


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


def kept_link_and_mode(manyan, base):
    """A rewritten manifest keeps its symlink and its permissions."""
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


def other_files(manyan, base):
    """A manifest's "files" come with the package, and TLC gets the jars of the
    project's own dependencies on its class path (#559)."""
    base.mkdir()
    deep = Repo(base, "deep")
    deep.commit({"Deep.tla": module("Deep"), "lib/deep.jar": "deep"}, "v1.0.0", files=["lib/deep.jar"])
    lib = Repo(base, "lib")
    lib.commit({"Lib.tla": module("Lib"), "lib/z.jar": "z", "data/a.jar": "a", "data/notes.txt": "n"}, "v1.0.0",
               files=["lib/z.jar", "data/a.jar", "data/notes.txt"], deps={"deep": {"git": deep.url, "version": "^1.0.0"}})
    # "files" come whatever the dependency's "modules" says, locked and hashed as modules
    p = Project(manyan, base, "p", {"lib": {"git": lib.url, "version": "^1.0.0", "modules": ["Lib.tla"]}})
    p.run("-sync")
    modules = p.dir / "tlasm_modules"
    held = ["Deep.tla", "Lib.tla", "a.jar", "deep.jar", "notes.txt", "z.jar"]
    check(sorted(f.name for f in modules.iterdir()) == held, f"installed: {list(modules.iterdir())}")
    lock = p.read("tlasm.lock")["packages"]["lib"]
    check(lock["files"] == ["Lib.tla", "data/a.jar", "data/notes.txt", "lib/z.jar"], lock)
    check(lock["hash"] == sha(modules, ["Lib.tla", "a.jar", "notes.txt", "z.jar"]), "the hash of the files")
    p.run("-sync", says=["2 packages up to date"])
    (modules / "a.jar").write_text("edited")
    (modules / "stray.jar").write_text("")
    p.run("-sync", says=["restored tlasm_modules/a.jar", "removed tlasm_modules/stray.jar"])
    check(sorted(f.name for f in modules.iterdir()) == held, "a sync restores the lock's files")

    # -backend tlc: a fake install, whose java writes what it gets
    home, log = base / "home", base / "java.log"
    target = {"Darwin": "macos", "Linux": "linux"}[platform.system()] + "-" + {"arm64": "arm64", "aarch64": "arm64"}.get(platform.machine(), "x86_64")
    tlc = home / f"backends/tlc/1.0.0-{target}"
    for path, name in ("tlc/bin/tlc", "bin"), ("tlc/jre/bin/java", "java"):
        (tlc / path).parent.mkdir(parents=True)
        (tlc / path).write_text(f'#!/bin/sh\nprintf "%s\\n" {name} "$@" > "{log}"\n')
        (tlc / path).chmod(0o755)
    (tlc / "installed.json").write_text(json.dumps({"checker": "tlc", "version": "1.0.0", "target": target, "release": "1", "sha256": "0" * 64}))

    def tlc_args(status=0, says=(), **env):
        log.unlink(missing_ok=True)
        r = subprocess.run([manyan, "-backend", "tlc", "Spec"], cwd=p.dir, env={**ENV, "MANYAN_HOME": str(home), **env},
                           capture_output=True, text=True, timeout=120)
        check(r.returncode == status, f"-backend tlc: exit {r.returncode}:\n{r.stdout}{r.stderr}")
        for s in says:
            check(s in r.stderr, f"-backend tlc: no {s!r} in:\n{r.stderr}")
        return log.read_text().split("\n")[:-1] if log.exists() else None

    got = tlc_args()
    library = "-DTLA-Library=tlasm_modules"
    check(got[:4] == ["java", "-XX:+UseParallelGC", library, "-cp"] and got[5] == "tlc2.TLC" and got[-1] == "Spec", got)
    cp = got[4].split(":")
    check(cp[0].endswith("tlc/lib/tla2tools.jar") and cp[1:] == ["tlasm_modules/a.jar", "tlasm_modules/z.jar"],
          f"the direct dependency's jars, in name order, and no other's: {cp}")
    # one named itself gets its jar too
    deps = p.read("tlasm.json")["dependencies"]
    p.manifest({**deps, "deep": {"git": deep.url, "version": "^1.0.0"}})
    p.run("-sync")
    check(tlc_args()[4].split(":")[1:] == ["tlasm_modules/a.jar", "tlasm_modules/deep.jar", "tlasm_modules/z.jar"], "named directly")
    (modules / "a.jar").write_text("edited")
    check(tlc_args(status=255, says=["run manyan -sync"]) is None, "an edited jar ran")
    p.run("-sync")

    # what the new lock no longer lists goes, the other files too, and no jar leaves the command as it was
    lib.commit({"Lib.tla": module("Lib")}, "v2.0.0", files=[])
    p.manifest({"lib": {"git": lib.url, "version": "^2.0.0"}})
    p.run("-sync")
    check(sorted(f.name for f in modules.iterdir()) == ["Lib.tla"], f"stale: {list(modules.iterdir())}")
    # no jar: TLC still searches tlasm_modules (#1014), unless the user gives it a library
    got = tlc_args()
    check(got[:3] == ["java", "-XX:+UseParallelGC", library] and got[4].endswith("tlc/lib/tla2tools.jar"), got)
    check(tlc_args(JAVA_TOOL_OPTIONS="-DTLA-Library=mine")[0] == "bin", "the user's TLA-Library was replaced")
    shutil.rmtree(modules)
    check(tlc_args()[0] == "bin", "no tlasm_modules and no jar: bin/tlc")

    # refused: not a package's path, a module's name, one a class path cannot have, two of a name
    for i, (files, says) in enumerate([(["../x.jar"], "not a path of \"files\""), (["-x.jar"], "not a path of"),
                                       (["a:b.jar"], "not a path of"), (["Lib.tla"], "not a path of"),
                                       (["x.TLA"], "not a path of"), ("x.jar", "is not an array"),
                                       (["missing.jar"], "is not in"), (["lib/z.jar", "data/z.jar"], "gives z.jar twice")]):
        bad = Repo(base, f"bad{i}")
        bad.commit({"Lib.tla": module("Lib"), "lib/z.jar": "z", "data/z.jar": "z"}, "v1.0.0", files=files)
        q = Project(manyan, base, f"q{i}", {"a": {"git": bad.url, "version": "1.0.0"}})
        q.fails("-sync", says=[says])
    other = Repo(base, "other")
    other.commit({"Other.tla": module("Other"), "Z.jar": "Z"}, "v1.0.0", files=["Z.jar"])
    zed = Repo(base, "zed")
    zed.commit({"Zed.tla": module("Zed"), "z.jar": "z"}, "v1.0.0", files=["z.jar"])
    q = Project(manyan, base, "clash", {"other": {"git": other.url, "version": "1.0.0"}, "zed": {"git": zed.url, "version": "1.0.0"}})
    q.fails("-sync", says=["other and zed both give file z.jar"])


def refused(manyan, base):
    """What a manifest cannot make git or the file system do."""
    base.mkdir()
    for url in ["-oProxyCommand=x@host:path", "git@-oProxyCommand=x:path", "git@host:-path", "ssh://-oProxyCommand=x/p",
                "https://host/-p", "ext::sh -c x", "http://host/p", "/local/path", "git://host/p"]:
        p = Project(manyan, base, f"u{len(list(base.iterdir()))}", {"a": {"git": url, "version": "1"}})
        p.fails("-sync", says=["not an https://, ssh:// or user@host:path URL"])
    for i, (dep, says) in enumerate([({"tag": "-x"}, "not a tag"), ({"commit": "-x"}, "not a commit"),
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
    ap.add_argument("--community")
    ap.add_argument("--net", action="store_true")
    args = ap.parse_args()
    manyan = str(Path(args.manyan).resolve())
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp).resolve()
        standard_example(tmp)
        tests = [packages, sync, unreadable, undeletable, shared_name, numbers, full_disk, locked_tag, unknown_fields, kept_link_and_mode, other_files, refused, standard_name]
        for test in tests:
            test(manyan, tmp / test.__name__)
        if args.community:
            community_local(manyan, tmp / "community", args.community)
        if args.net:
            community_net(manyan, tmp / "net")
    print("tlasm.py: passed")


if __name__ == "__main__":
    main()
