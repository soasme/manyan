"""The checker manager, manyan -backend and -backend-* (docs/backends.md), on a
fake index of fake checkers reached by file://: each fake writes the arguments
it got to FAKE_LOG and exits with FAKE_STATUS.

usage: backends.py MANYAN [--net]

With --net, also the real release of soasme/tlaplus-mc-standalone: TLC,
Apalache, tlc-rs and bbcvc-tla-rs, on a good, a bad and a deadlocking spec.
It needs the network, so it is not part of `make test`; the gates
workflow's backends job runs it.
"""
import argparse
import hashlib
import io
import json
import os
import platform
import re
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
from pathlib import Path
import itf_check
import tmpdirs  # noqa: E402,F401  (#1744)

TARGET = {"Darwin": "macos", "Linux": "linux"}[platform.system()] + "-" + {"arm64": "arm64", "aarch64": "arm64", "x86_64": "x86_64", "AMD64": "x86_64"}[platform.machine()]
FAKE = """#!/bin/sh
printf '%s\\n' "$0" "$@" > "$FAKE_LOG"
[ -n "$FAKE_OUT" ] && echo "$FAKE_OUT"
[ -n "$TLA_LIBRARY" ] && echo "$TLA_LIBRARY" > "$FAKE_LOG.lib"
[ -n "$TLA_LIBRARY_PATH" ] && echo "$TLA_LIBRARY_PATH" > "$FAKE_LOG.libpath"
pwd -P > "$FAKE_LOG.cwd"
for a in "$@" "$TLA_LIBRARY" "$TLA_LIBRARY_PATH"; do
  d=${a#-DTLA-Library=}
  case "$d" in */library) [ -d "$d" ] && for f in "$d"/*.tla; do echo "$(basename "$f") $(readlink -f "$f")"; done > "$FAKE_LOG.library" && cat "$d"/*.tla > "$FAKE_LOG.library.text";; esac
done
for last; do :; done
for a; do case "$a" in *.cfg) cp "$a" "$FAKE_LOG.cfg" 2>/dev/null;; esac; done
[ -f "$last.tla" ] && cp "$last.tla" "$FAKE_LOG.module"
for f in "$(dirname "$last")"/*.tla; do echo "$(basename "$f") $(readlink -f "$f")"; done > "$FAKE_LOG.modules" 2>/dev/null
[ -n "$FAKE_SIGNAL" ] && kill -$FAKE_SIGNAL $$
[ -n "$FAKE_SLEEP" ] && echo $$ > "$FAKE_LOG.pid" && exec sleep "$FAKE_SLEEP"
exit ${FAKE_STATUS:-0}
"""
RUNS = {"tlc": ["-metadir", "{tmp}", "-config", "{config}", "{module}"],
        "tlc-rs": ["-config", "{config}", "{module}"],
        "apalache": ["check", "--config={config}", "--length=10", "{module}"],
        "dive": ["check", "{module}", "--config", "{config}"], "nocfg": ["check", "{module}"], "nomod": ["check"], "norun": None,
        "posit": ["check", "{module}", "{config}"], "joint": ["check", "--files={module},{config}"],
        "glued": ["check", "-s{module}", "{config}"],
        "stla": ["tlc", "{module}"], "taehoon-tla-rs": ["tlc", "{module}"], "tlx": ["check", "-tlc", "{module}"],
        "warpspec": ["check", "{module}"], "diodor": ["{module}"], "irontla": ["--no-gpu", "-config", "{config}", "{module}"],
        "tla-ts": ["tlc2.TLC", "-config", "{config}", "{module}"], "tlc-static": ["-metadir", "{tmp}", "-config", "{config}", "{module}"],
        "tlaplusplus": ["run-tla", "--module", "{module}", "--config", "{config}", "--work-dir", "{tmp}"],
        "tla-rs": ["--config", "{config}", "{module}"], "moon-tla": ["check", "{module}", "--cfg", "{config}"]}


def check(cond, what):
    if not cond:
        sys.exit(f"backends.py: FAILED: {what}")


def archive(base, name, version, evil=False, extra=b""):
    """name's fake as a .tar.gz at base, and its index entry."""
    path = base / f"{name}-{version}-{TARGET}.tar.gz"
    with tarfile.open(path, "w:gz") as t:
        def add(member, data, mode=0o644):
            info = tarfile.TarInfo(member)
            info.size, info.mode = len(data), mode
            t.addfile(info, io.BytesIO(data))
        add(f"{name}/bin/{name}", FAKE.encode(), 0o755)
        if name == "tlc":
            add("tlc/jre/bin/java", FAKE.encode(), 0o755)
        run = RUNS.get(name, ["{module}"])
        add(f"{name}/checker.json", json.dumps({"checker": name, "version": version, **({"run": run} if run else {})}).encode())
        if evil:
            add(f"{name}/../escape", b"x")
        if extra:
            add(f"{name}/rebuild", extra)
    return {"checker": name, "version": version, "target": TARGET, "url": f"file://{path}",
            "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}


class Manyan:
    def __init__(self, manyan, base):
        self.manyan, self.base = manyan, base
        self.home, self.log = base / "home", base / "fake.log"
        self.env = dict(os.environ, MANYAN_HOME=str(self.home), TMPDIR=str(base), FAKE_LOG=str(self.log),
                        MANYAN_BACKENDS_INDEX=f"file://{base}/index.json", MANYAN_BACKENDS_RELEASES=f"file://{base}/releases")
        self.env.pop("FAKE_STATUS", None)

    def index(self, *entries, release="20261223", path="index.json"):
        (self.base / path).parent.mkdir(parents=True, exist_ok=True)
        (self.base / path).write_text(json.dumps({"release": release, "artifacts": list(entries)}))

    def run(self, *args, status=0, says=(), cwd=None, **env):
        self.log.unlink(missing_ok=True)
        p = subprocess.run([self.manyan, *args], cwd=cwd or self.base, env={**self.env, **env}, capture_output=True, text=True, timeout=120)
        out = p.stdout + p.stderr
        check(p.returncode == status, f"{args}: exit {p.returncode}, not {status}:\n{out}")
        for s in says:
            check(s in out, f"{args}: no {s!r} in:\n{out}")
        return out

    def argv(self):
        """What the fake got, its path first."""
        lines = self.log.read_text().split("\n")[:-1]
        return lines[0], lines[1:]

    def ran(self, *args, **kw):
        """args run the fake once: its arguments, with the scratch directory as TMP."""
        self.run(*args, **kw)
        path, got = self.argv()
        return path, [a if not a.startswith(str(self.base)) else "TMP" for a in got]

    def leftovers(self):
        return sorted(p.name for p in self.home.rglob(".tmp-*")) + sorted(p.name for p in self.base.glob(".tmp-*"))


def standard(m):
    """An index of fake checkers."""
    m.index(archive(m.base, "tlc", "1.0.0"), archive(m.base, "tlc", "2.0.0"), archive(m.base, "tlc-rs", "0.4.0"),
            archive(m.base, "apalache", "0.1.0"), archive(m.base, "dive", "0.2.1"), archive(m.base, "nocfg", "1.0.0"),
            archive(m.base, "nomod", "1.0.0"), archive(m.base, "norun", "1.0.0"),
            archive(m.base, "posit", "1.0.0"), archive(m.base, "joint", "1.0.0"),
            archive(m.base, "glued", "1.0.0"))


def odd_names(m):
    """Brackets and braces in a URL are not curl's globs, and a relative
    MANYAN_HOME with a colon is not tar's remote host."""
    for sub in ["idx[1]", "idx{a,b}"]:
        (m.base / sub).mkdir()
        m.index(archive(m.base / sub, "tlc", "1.0.0"), path=f"{sub}/index.json")
        m.run("-backend-install", "tlc", MANYAN_BACKENDS_INDEX=f"file://{m.base}/{sub}/index.json", MANYAN_HOME=str(m.base / f"h{sub}"))
    m.run("-backend-install", "tlc", MANYAN_BACKENDS_INDEX=f"file://{m.base}/{sub}/index.json", MANYAN_HOME="h:x")


def install(m):
    standard(m)
    out = m.run("-backend-list", "-all")
    check(out.splitlines()[0] == "tlc 1.0.0" and "apalache 0.1.0" in out, out)
    check(m.run("-backend-list") == "", "nothing is installed yet")
    out = m.run("-backend-install", "tlc@1.0.0", says=["installing tlc 1.0.0"])
    check("chmod:" not in out, "the scratch directory's cleanup complained: " + out)
    marker = json.loads((m.home / f"backends/tlc/1.0.0-{TARGET}/installed.json").read_text())
    check(marker["release"] == "20261223" and marker["version"] == "1.0.0" and len(marker["sha256"]) == 64, marker)
    check("installing" not in m.run("-backend-install", "tlc@1.0.0"), "installed twice")
    check(m.run("-backend-list") == f"tlc 1.0.0 {TARGET} release 20261223\n", "-backend-list")
    out = m.run("-backend-list", "-all")
    check("tlc 1.0.0 (installed)" in out and "tlc 2.0.0\n" in out, "-backend-list -all marks the installed version only:\n" + out)
    m.run("-backend-install", "nope", status=255, says=["no nope"])
    m.run("-backend-install", "tlc@9", status=255, says=["no tlc 9"])
    m.run("-backend-install", "../x", status=255, says=["usage"])
    # an unknown version is not installed, and says what is
    m.run("-backend", "tlc@3.0.0", "Spec", status=255, says=["tlc@1.0.0", "tlc@2.0.0"])
    check(m.leftovers() == [], m.leftovers())


def exits_zero(m):
    """The index's violation_exit_code 0 is kept with the install and said."""
    m.index(dict(archive(m.base, "tlc", "1.5.7"), violation_exit_code=0), archive(m.base, "tlc", "1.8.0"))
    said = "tlc 1.5.7 exits 0 even on a violation"
    for args in (["-backend-install", "tlc@1.5.7"], ["-backend", "tlc@1.5.7", "Spec"]):
        m.run(*args, says=[said])
    check("exits 0" not in m.run("-backend", "tlc@1.8.0", "Spec"), "1.8.0 is not said to")


def tlc_family(m):
    standard(m)
    m.run("-backend-install", "tlc@1.0.0"), m.run("-backend-install", "tlc-rs")
    spec = m.base / "Spec.tla"
    spec.write_text("")
    # TLC's flags go through, with TLC's scratch directory unless the user gives one
    path, got = m.ran("-backend", "tlc@1.0.0", "-workers", "2", "-config", "S.cfg", "-deadlock", "Spec")
    check(path.endswith(f"backends/tlc/1.0.0-{TARGET}/tlc/bin/tlc"), path)
    check(got == ["-workers", "2", "-config", "S.cfg", "-deadlock", "-metadir", "TMP", "Spec"], got)
    check(m.ran("-backend", "tlc", "-metadir", "m", "-noTE", "Spec")[1] == ["-metadir", "m", "-noGenerateSpecTE", "Spec"], "-metadir, -noTE")
    check(m.ran("-backend", "tlc-rs", "Spec")[1] == ["-metadir", "TMP", "Spec"], "tlc-rs's states go to the scratch directory too")
    m.run("-backend", "tlc", "-Dk=v", "Spec", status=255, says=["JAVA_TOOL_OPTIONS"])
    check(m.ran("-backend", "tlc", "-config", "MDP.cfg", "Spec")[1] == ["-config", "MDP.cfg", "-metadir", "TMP", "Spec"], "a value that starts with D (#324)")
    # a Manyan flag no other checker has is refused, and nothing runs
    check(m.ran("-backend", "tlc", "-workers", "2", "--", "-foo", "bar", "Spec")[1] == ["-workers", "2", "-foo", "bar", "-metadir", "TMP", "Spec"], "--")
    check(m.ran("-backend", "tlc", "--", "-metadir", "m", "Spec")[1] == ["-metadir", "m", "Spec"], "-metadir after -- (#326)")
    for flag in ["-jit", "-symbolic", "-strict", "-timeout"]:
        m.run("-backend", "tlc", flag, "Spec", status=255, says=[f"{flag} is Manyan's own"])
        check(not m.log.exists(), f"{flag} ran the checker")
    m.run("-backend", "tlc", "-workers", status=255, says=["no module"])
    # the one of the latest release, of those installed
    m.index(archive(m.base, "tlc", "2.0.0"), release="20261223.1")
    m.run("-backend-install", "tlc@2.0.0")
    check("/2.0.0-" in m.ran("-backend", "tlc", "Spec")[0], "the newest installed")
    # TLC's statuses are Manyan's; the others are not, and never 0
    for given, want in [(0, 0), (11, 11), (12, 12), (13, 13), (75, 75), (150, 150), (151, 151), (255, 255), (4, 255), (3, 255), (2, 255), (124, 255)]:
        out = m.run("-backend", "tlc-rs", "Spec", status=want, FAKE_STATUS=str(given))
        check(given == want or f"exited {given}" in out, out)
    # a checker killed by a signal, as by the kernel when it runs out of memory, is 255 and says so (#327)
    for sig, number in [("KILL", 9), ("SEGV", 11)]:
        m.run("-backend", "tlc-rs", "Spec", status=255, says=[f"tlc-rs killed by signal {number}; reporting 255"], FAKE_SIGNAL=sig)


def jars(m):
    """A project's jars are on TLC's class path: those of the packages it
    names itself (#559)."""
    standard(m)
    m.run("-backend-install", "tlc@1.0.0")
    env = dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1", GIT_AUTHOR_NAME="t",
               GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t")

    def repo(name, jar, **manifest):
        d = m.base / name
        d.mkdir()
        (d / f"{name}.tla").write_text(f"---- MODULE {name} ----\n====\n")
        (d / jar).write_bytes(b"PK\0" + jar.encode())
        (d / "tlasm.json").write_text(json.dumps({"tlasm": 1, "files": [jar], **manifest}))
        for args in [["init", "-q"], ["add", "-A"], ["commit", "-qm", "c"]]:
            subprocess.run(["git", *args], cwd=d, env=env, check=True, capture_output=True)
        return {"git": f"file://{d}", "commit": subprocess.run(["git", "rev-parse", "HEAD"], cwd=d, env=env, check=True,
                                                              capture_output=True, text=True).stdout.strip()}

    inner = repo("Inner", "inner.jar")
    outer = repo("Outer", "z.jar", dependencies={"Inner": inner})
    own = repo("Own", "a.jar")
    p = m.base / "project"
    p.mkdir()
    (p / "Spec.tla").write_text("")
    (p / "tlasm.json").write_text(json.dumps({"tlasm": 1, "dependencies": {"Outer": outer}, "devDependencies": {"Own": own}}))
    check(m.ran("-backend", "tlc", "Spec", cwd=p)[0].endswith("tlc/bin/tlc"), "no lock, no jars")
    m.run("-sync", cwd=p)
    check(sorted(f.name for f in (p / "tlasm_modules").iterdir() if f.name != ".tlasm-installed") == ["Inner.tla", "Outer.tla", "Own.tla", "a.jar", "inner.jar", "z.jar"], "-sync")
    m.run("-backend", "tlc", "-deadlock", "Spec", cwd=p)
    java, got = m.argv()
    root = java[:-len("/jre/bin/java")]
    check(java.endswith("tlc/jre/bin/java"), java)
    library = "-DTLA-Library=tlasm_modules"
    check(got[:5] == ["-XX:+UseParallelGC", library, "-cp", f"{root}/lib/tla2tools.jar:tlasm_modules/a.jar:tlasm_modules/z.jar", "tlc2.TLC"], got)
    check(got[5] == "-deadlock" and got[-1] == "Spec", got)
    (p / "tlasm_modules" / "a.jar").write_bytes(b"other")
    m.run("-backend", "tlc", "Spec", cwd=p, status=255, says=["does not match tlasm.lock"])
    check(not m.log.exists(), "TLC ran with a jar the lock does not pin")
    m.run("-sync", cwd=p)
    m.run("-remove", "Own", cwd=p)
    check(not (p / "tlasm_modules" / "a.jar").exists(), "-remove left its jar")
    # no jar: TLC still searches tlasm_modules (#1014), unless the user gives it a library
    m.run("-remove", "Outer", cwd=p)
    m.run("-backend", "tlc", "Spec", cwd=p)
    check(m.argv()[1][1:4] == [library, "-cp", f"{root}/lib/tla2tools.jar"], m.argv())
    check(m.ran("-backend", "tlc", "Spec", cwd=p, JAVA_TOOL_OPTIONS="-DTLA-Library=mine")[0].endswith("tlc/bin/tlc"), "the user's TLA-Library was replaced")


def library(m):
    """Every checker gets the project's tlasm_modules as its source, README or
    --help says, or Manyan says it has no way to (#2004, #2076)."""
    names = ["bbcvc-tla-rs", "diodor", "dive", "everystate", "irontla", "manyan", "moon-tla", "stla", "taehoon-tla-rs", "tla-lean", "tla-mc",
             "tla-rs", "tla-ts", "tlac", "tlago", "tlaplusplus", "tlc", "tlc-rs", "tlc-static", "tlx", "warpspec", "apalache", "aemiformal"]
    m.index(*(archive(m.base, name, "1.0.0") for name in names))
    for name in names:
        m.run("-backend-install", name)
    p = m.base / "project"
    (p / "tlasm_modules").mkdir(parents=True)
    (p / "tlasm.json").write_text(json.dumps({"tlasm": 1}))
    (p / "Spec.tla").write_text("")
    given = lambda name, **env: m.ran("-backend", name, "Spec.tla", cwd=p, **env)[1]
    notice = "has no library path: the modules of tlasm_modules are not visible to it"
    check(given("diodor") == ["Spec.tla"], "no module, no option")
    check(notice not in m.run("-backend", "aemiformal", "Spec.tla", cwd=p), "no module, no notice")
    check(given("apalache") == ["check", "Spec.tla"], "no module, no links")
    (p / "tlasm_modules" / "Helper.tla").write_text("")
    at, joined = "tlasm_modules", "-DTLA-Library=tlasm_modules"
    for name, want in [
            ("bbcvc-tla-rs", ["--library", at, "-metadir", "TMP", "Spec.tla"]), ("diodor", ["--library", at, "Spec.tla"]),
            ("dive", ["check", "--library-path", at, "Spec.tla"]), ("everystate", [joined, "Spec.tla"]),
            ("irontla", ["-TLA-Library", at, "--no-gpu", "Spec.tla"]),
            ("stla", [joined, "tlc", "Spec.tla"]), ("taehoon-tla-rs", ["--lib", at, "tlc", "Spec.tla"]),
            ("tla-lean", ["-I", at, "Spec.tla"]), ("tla-mc", ["-lib", at, "Spec.tla"]), ("tla-ts", [joined, "tlc2.TLC", "Spec.tla"]),
            ("tlago", ["-I", at, "Spec.tla"]), ("tlc-static", [joined, "-metadir", "TMP", "Spec.tla"]),
            ("tlx", ["check", "-I", at, "-tlc", "Spec.tla"]), ("warpspec", ["check", "--lib", at, "Spec.tla"])]:
        got = given(name)
        check(got == want, f"{name}: {got}, not {want}")
    lib = Path(f"{m.log}.lib")
    check(given("tlac") == ["Spec.tla"] and lib.read_text() == at + "\n", "tlac: TLA_LIBRARY")
    given("tlac", TLA_LIBRARY="mine")
    check(lib.read_text() == "mine\n", "the user's TLA_LIBRARY was replaced")
    check(given("tlc-rs") == ["-metadir", "TMP", "Spec.tla"] and lib.read_text() == at + "\n", "tlc-rs: TLA_LIBRARY")
    given("tlc-rs", TLA_LIBRARY="mine")
    check(lib.read_text() == "mine\n", "the user's TLA_LIBRARY was replaced in tlc-rs")
    check(given("tlaplusplus")[:3] == ["run-tla", "--module", "Spec.tla"] and Path(f"{m.log}.libpath").read_text() == at + "\n", "tlaplusplus: TLA_LIBRARY_PATH")
    check(given("stla", JAVA_TOOL_OPTIONS="-DTLA-Library=mine") == ["tlc", "Spec.tla"], "the user's TLA-Library was replaced")
    check(notice in m.run("-backend", "aemiformal", "Spec.tla", cwd=p), "aemiformal: no notice")
    for name in "apalache", "tla-rs", "moon-tla":
        check(notice not in m.run("-backend", name, "Spec.tla", cwd=p), f"{name}: a notice, with links")
    check(notice not in m.run("-backend", "manyan", "Spec.tla", cwd=p) and m.argv()[1] == ["Spec.tla"], "manyan reads them itself")


def builtin(m):
    """A spec that EXTENDS Apalache or Variants, which Manyan has built in and
    a checker has not, gives a checker that takes a library one of the
    project's tlasm_modules and those modules' text, unless a file of the spec's
    directory or of tlasm_modules has the module."""
    names = ["diodor", "tlac", "tlc", "aemiformal", "apalache", "tla-rs", "moon-tla"]
    m.index(*(archive(m.base, name, "1.0.0") for name in names))
    for name in names:
        m.run("-backend-install", name)
    p = m.base / "builtin"
    (p / "tlasm_modules").mkdir(parents=True)
    (p / "tlasm.json").write_text(json.dumps({"tlasm": 1}))
    (p / "Spec.tla").write_text("---- MODULE Spec ----\nEXTENDS Apalache, Variants\n====\n")
    (p / "tlasm_modules" / "Helper.tla").write_text("")
    library = Path(f"{m.log}.library")

    def held(name, *args, **env):
        """The checker's arguments, and the modules its library held, each with the file it is."""
        library.unlink(missing_ok=True)
        path, got = m.ran("-backend", name, *args, "Spec.tla", cwd=p, **env)
        return got, {k: v.replace(str(m.base), "BASE") for k, v in dict(line.split() for line in library.read_text().split("\n") if line).items()} if library.exists() else {}

    got, mods = held("diodor")
    check(got == ["--library", "TMP", "Spec.tla"], got)
    check(sorted(mods) == ["Apalache.tla", "Helper.tla", "Variants.tla"], mods)
    check(mods["Helper.tla"] == str(p / "tlasm_modules/Helper.tla").replace(str(m.base), "BASE"), "Helper is the project's own, linked")
    check(all("/library/" in mods[f"{n}.tla"] for n in ("Apalache", "Variants")), f"the built-in modules are written in the library: {mods}")
    text = Path(f"{library}.text").read_text()
    check("---- MODULE Apalache ----" in text and "Guess(" in text and "---- MODULE Variants ----" in text and "VariantTag(" in text, "the text of both modules")
    # TLC runs its Java with the library; tlac takes it from TLA_LIBRARY
    library.unlink(missing_ok=True)
    path, got = m.ran("-backend", "tlc", "Spec.tla", cwd=p)
    check(path.endswith("tlc/jre/bin/java") and got[1].startswith("-DTLA-Library=") and sorted(dict(line.split() for line in library.read_text().split("\n") if line)) == ["Apalache.tla", "Helper.tla", "Variants.tla"], got)
    library.unlink(missing_ok=True)
    m.run("-backend", "tlac", "Spec.tla", cwd=p)
    check(Path(f"{m.log}.lib").read_text().startswith(str(m.base)) and "Variants.tla" in library.read_text(), "tlac: TLA_LIBRARY")
    # a module of tlasm_modules is the project's, and a file beside the spec is the spec's: neither is written
    (p / "tlasm_modules" / "Variants.tla").write_text("---- MODULE Variants ----\n====\n")
    got, mods = held("diodor")
    check(mods["Variants.tla"].endswith("/builtin/tlasm_modules/Variants.tla") and "/library/" in mods["Apalache.tla"], mods)
    (p / "Apalache.tla").write_text("---- MODULE Apalache ----\n====\n")
    got, mods = held("diodor")
    check(sorted(mods) == ["Helper.tla", "Variants.tla"], mods)
    # the user's TLA-Library stands, and a spec that names neither is given none
    check(m.ran("-backend", "tlc", "Spec.tla", cwd=p, JAVA_TOOL_OPTIONS="-DTLA-Library=mine")[0].endswith("tlc/bin/tlc"), "the user's TLA-Library was replaced")
    (p / "Spec.tla").write_text("---- MODULE Spec ----\n====\n")
    (p / "Apalache.tla").unlink()
    (p / "tlasm_modules" / "Variants.tla").unlink()
    (p / "tlasm_modules" / "Helper.tla").unlink()
    check(m.ran("-backend", "diodor", "Spec.tla", cwd=p)[1] == ["Spec.tla"], "a spec that names neither module is given no library")
    # a checker with no way to take a library is told
    (p / "Spec.tla").write_text("---- MODULE Spec ----\nEXTENDS Variants\n====\n")
    m.run("-backend", "aemiformal", "Spec.tla", cwd=p, says=["has no library path: Apalache, Variants and the modules of tlasm_modules are not visible to it"])
    for name in "tla-rs", "moon-tla":
        m.run("-backend", name, "Spec.tla", cwd=p, says=["has no library path: Apalache and Variants are not visible to it"])
    check("has no library path" not in m.run("-backend", "apalache", "Spec.tla", cwd=p), "Apalache has both of its own")
    check(not m.leftovers(), m.leftovers())


def linked(m):
    """A checker that looks only in the spec's directory runs on a scratch
    directory of links to it and to tlasm_modules, and leaves the project as
    it was (#2076)."""
    names = ["apalache", "tla-rs", "moon-tla"]
    m.index(*(archive(m.base, name, "1.0.0") for name in names))
    for name in names:
        m.run("-backend-install", name)
    p = m.base / "project"
    (p / "tlasm_modules").mkdir(parents=True)
    (p / "tlasm.json").write_text(json.dumps({"tlasm": 1}))
    for name, text in [("Spec.tla", ""), ("Spec.cfg", ""), ("Own.tla", "own"), ("tlasm_modules/Own.tla", "library's"), ("tlasm_modules/Helper.tla", "")]:
        (p / name).write_text(text)
    before = sorted(str(f.relative_to(p)) for f in p.rglob("*"))
    for name in names:
        for spec, cwd in [("project/Spec", m.base), ("Spec.tla", p)]:
            out = m.run("-backend", name, spec, cwd=cwd)
            modules = dict(line.split() for line in Path(f"{m.log}.modules").read_text().split("\n") if line)
            check(modules == {"Spec.tla": str(p / "Spec.tla"), "Own.tla": str(p / "Own.tla"), "Helper.tla": str(p / "tlasm_modules/Helper.tla")},
                  f"{name} from {cwd}: the links are {modules}")
            module, = [Path(a) for a in m.argv()[1] if a.endswith("Spec.tla") or a.endswith("Spec")]
            check(p not in [module.parent, *module.parent.parents], f"{name}: the links are in the project: {module}")
            config, = [Path(a.removeprefix("--config=")) for a in m.argv()[1] if a.endswith("Spec.cfg")]   # its config, beside the module, as it was beside the spec
            check(config.parent == module.parent, f"{name}: {m.argv()[1]}")
            check(sorted(str(f.relative_to(p)) for f in p.rglob("*")) == before, f"{name} wrote in the project")
            check(not m.leftovers(), f"{name} left {m.leftovers()}")
            check("no library path" not in out, out)


def entered(m):
    """TLC, and the checkers that search a library only for a module named
    without a directory, run in the spec's directory, with the module named
    without one and the user's paths as they were (#2075)."""
    names = ["stla", "tlac", "tlc", "tlc-static", "diodor"]
    m.index(*(archive(m.base, name, "1.0.0") for name in names))
    for name in names:
        m.run("-backend-install", name)
    p = m.base / "project"
    (p / "tlasm_modules").mkdir(parents=True)
    (p / "tlasm.json").write_text(json.dumps({"tlasm": 1}))
    (p / "Spec.tla").write_text("")
    (p / "tlasm_modules" / "Helper.tla").write_text("")
    cwd_of = lambda: Path(f"{m.log}.cwd").read_text().strip()
    library = f"-DTLA-Library={p}/tlasm_modules"
    # from the parent, as from the project: where it runs, what it is given
    for args in (["project/Spec"], ["project/Spec.tla"], [str(p / "Spec.tla")]):
        m.run("-backend", "stla", *args)
        check(cwd_of() == str(p) and m.argv()[1] == [library, "tlc", "Spec.tla"], f"stla {args}: {m.argv()}")
    m.run("-backend", "tlac", "project/Spec.tla")
    check(cwd_of() == str(p) and m.argv()[1] == ["Spec.tla"] and Path(f"{m.log}.lib").read_text() == f"{p}/tlasm_modules\n", "tlac")
    m.run("-backend", "tlc-static", "-config", "Other.cfg", "project/Spec.tla")
    got = m.argv()[1]
    check(cwd_of() == str(p) and got[:2] == [library, "-metadir"] and got[3:] == ["-config", f"{m.base}/Other.cfg", "Spec.tla"], f"tlc-static: {got}")
    m.run("-backend", "tlc", "-config", "Other.cfg", "-userFile", "u.out", "-dump", "dot,colorize", "d.dot", "-workers", "2", "-recover", "ck", "-dumptrace", "json", "t.json", "-LOADTRACE", "tla", "l.tla", "--", "-x", "rel", "project/Spec.tla")
    java, got = m.argv()
    check(cwd_of() == str(p) and java.endswith("tlc/jre/bin/java"), java)
    want = ["-config", f"{m.base}/Other.cfg", "-userFile", f"{m.base}/u.out", "-dump", "dot,colorize", f"{m.base}/d.dot", "-workers", "2", "-recover", f"{m.base}/ck", "-dumptrace", "json", f"{m.base}/t.json", "-LOADTRACE", "tla", f"{m.base}/l.tla", "-x", "rel"]
    rest = got[got.index("tlc2.TLC") + 1:]
    check(rest[:-3] == want and rest[-3] == "-metadir" and rest[-1] == "Spec.tla", f"tlc: {got}")
    # no other option is matched in any case: TLC does not, so -Config is not a file option
    m.run("-backend", "tlc", "-Config", "Other.cfg", "project/Spec.tla")
    got = m.argv()[1]
    check(got[got.index("tlc2.TLC") + 1:][:2] == ["-Config", "Other.cfg"], f"-Config was changed: {got}")
    # a spec with no directory runs where it was, as before; and a checker that is not so keeps its directory
    m.run("-backend", "stla", "Spec.tla", cwd=p)
    check(cwd_of() == str(p), "in the project")
    m.run("-backend", "diodor", "project/Spec.tla")
    check(cwd_of() == str(m.base) and m.argv()[1][-1] == "project/Spec.tla", "diodor was moved")
    # a spec reached through ..
    m.run("-backend", "tlac", "../Spec.tla", cwd=p / "tlasm_modules")
    check(cwd_of() == str(p) and m.argv()[1] == ["Spec.tla"], "tlac from below")


def apalache(m):
    standard(m)
    m.run("-backend-install", "apalache")
    (m.base / "Spec.cfg").write_text("")
    spec = m.ran("-backend", "apalache", "-length", "5", "-deadlock", "-inv", "Inv", "-symbolic", "Spec")
    check(spec[1] == ["check", "--length=5", "--no-deadlock", "--inv=Inv", "--config=Spec.cfg", "Spec.tla"], spec[1])
    check(m.ran("-backend", "apalache", "-config", "Other.cfg", "Spec.tla")[1] == ["check", "--config=Other.cfg", "Spec.tla"], "-config")
    (m.base / "Spec.cfg").unlink()
    check(m.ran("-backend", "apalache", "-max-error", "2", "-cinit", "CI", "-run-dir", "d", "Spec")[1]
          == ["check", "--max-error=2", "--cinit=CI", "--run-dir=d", "Spec.tla"], "no config, no flag")
    check(m.ran("-backend", "apalache", "-length", "5", "--", "--smt-solver=cvc5", "Spec")[1] == ["check", "--length=5", "--smt-solver=cvc5", "Spec.tla"], "--")
    for flag in [["-workers", "2"], ["-simulate"], ["-metadir", "m"]]:
        m.run("-backend", "apalache", *flag, "Spec", status=255, says=[f"no counterpart of {flag[0]}"])
        check(not m.log.exists(), f"{flag} ran the checker")
    m.run("-backend", "apalache", "-length", "Spec", status=255, says=["takes an argument"])
    m.run("-backend", "apalache", "-inv", "x > 1", "Spec", status=255, says=["operator names"])
    check(m.ran("-backend", "apalache", "-inv", "A,B_1", "Spec")[1][1] == "--inv=A,B_1", "-inv with names")
    # Apalache's 12 is a deadlock, or another violation, as its outcome line says
    m.run("-backend", "apalache", "Spec", status=11, FAKE_STATUS="12", FAKE_OUT="The outcome is: Deadlock\nEXITCODE: ERROR (12)")
    m.run("-backend", "apalache", "Spec", status=12, FAKE_STATUS="12", FAKE_OUT="The outcome is: Error\nEXITCODE: ERROR (12)")
    out = m.run("-backend", "apalache", "Spec", status=0, FAKE_OUT="no deadlock here")
    check("no deadlock here" in out, "the checker's output goes on")


def unmapped(m):
    """A checker with no table runs with its checker.json's arguments, and -config."""
    standard(m)
    m.run("-backend-install", "dive")
    (m.base / "Spec.cfg").write_text("")
    check(m.ran("-backend", "dive", "Spec")[1] == ["check", "Spec", "--config", "Spec.cfg"], "dive with the module's cfg")
    check(m.ran("-backend", "dive", "-config", "A.cfg", "Spec")[1] == ["check", "Spec", "--config", "A.cfg"], "dive with -config")
    (m.base / "Spec.cfg").unlink()
    check(m.ran("-backend", "dive", "Spec")[1] == ["check", "Spec"], "dive with no cfg")
    check(m.ran("-backend", "dive", "--", "-x", "Spec")[1] == ["check", "-x", "Spec"], "dive with --")
    # a bare name is its .tla file, as Manyan reads it; with no such file it goes as written (#1996)
    (m.base / "Spec.tla").write_text("")
    for spec in "Spec", "Spec.tla":
        check(m.ran("-backend", "dive", spec)[1] == ["check", "Spec.tla"], f"dive given {spec}")
    (m.base / "Spec.tla").unlink()
    m.run("-backend", "dive", "-workers", "2", "Spec", status=255, says=["no counterpart of -workers"])
    # a run that does not take the module checks nothing, and a -config it has no place for is not dropped (#323)
    for name in "nomod", "norun":
        m.run("-backend-install", name)
        m.run("-backend", name, "Spec", status=255, says=['no "run" that takes {module}; nothing was run'])
        check(not m.log.exists(), f"{name} was run")
    # with no cfg, only a flag goes with its {config}: never the module (#637)
    for name in "posit", "joint", "glued":
        m.run("-backend-install", name)
    check(m.ran("-backend", "posit", "Spec")[1] == ["check", "Spec"], "a positional {config} with no cfg")
    check(m.ran("-backend", "glued", "Spec")[1] == ["check", "-sSpec"], "a flag holding {module} before {config}")
    m.log.unlink()
    m.run("-backend", "joint", "Spec", status=255, says=["takes the module and the config in one argument; nothing was run"])
    check(not m.log.exists(), "joint was run with no module")
    m.run("-backend-install", "nocfg")
    check(m.ran("-backend", "nocfg", "Spec")[1] == ["check", "Spec"], "nocfg")
    m.run("-backend", "nocfg", "-config", "A.cfg", "Spec", status=255, says=["nocfg has no counterpart of -config"])


def signalled(m):
    """SIGTERM or SIGHUP ends the checker too, and the scratch directory goes (#582)."""
    standard(m)
    m.run("-backend-install", "dive")
    m.run("-backend-install", "apalache")
    pidfile, tmp = Path(f"{m.log}.pid"), m.base / "tmpdir"
    tmp.mkdir()
    for name, sig in ("dive", signal.SIGTERM), ("apalache", signal.SIGHUP):   # apalache's output goes through Manyan
        pidfile.unlink(missing_ok=True)
        p = subprocess.Popen([m.manyan, "-backend", name, "Spec"], cwd=m.base, env={**m.env, "TMPDIR": str(tmp), "FAKE_SLEEP": "60"},
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        for _ in range(300):
            if pidfile.exists() and pidfile.read_text().endswith("\n"):
                break
            time.sleep(0.1)
        checker = int(pidfile.read_text())
        p.send_signal(sig)
        check(p.wait(timeout=30) == -sig, f"{name}: not ended by {sig}")
        try:
            os.kill(checker, signal.SIGKILL)
            check(False, f"{name}'s checker outlived Manyan")
        except ProcessLookupError:
            pass
        check(not list(tmp.iterdir()), f"{name}: scratch left")


def refused_downloads(m):
    good = archive(m.base, "tlc", "1.0.0")
    bad = dict(good, sha256="0" * 64, version="6.6.6")
    bad["url"] = good["url"]
    (m.base / "evil").mkdir()
    evil = archive(m.base / "evil", "evil", "1.0.0", evil=True)
    m.index(bad, evil, dict(good, version="7.7.7", url="https://example.invalid/x.tar.gz"))
    m.run("-backend-install", "tlc@6.6.6", status=255, says=["not the index's"])
    # tar's listing says the first, the linked libraries' unpacking the second
    out = m.run("-backend-install", "evil", status=255)
    check("outside of evil/" in out or "leaves the directory" in out, out)
    check(not (m.base / "escape").exists() and not (m.base / "evil/escape").exists(), "the archive unpacked outside")
    m.run("-backend-install", "tlc@7.7.7", status=255, says=["cannot download"])
    m.index(good, dict(good, version="../x"))
    m.run("-backend-install", "tlc@1.0.0", status=255, says=["bad entry for tlc"])
    m.index(dict(good, sha256="abc"))
    m.run("-backend-install", "tlc@1.0.0", status=255, says=["bad entry for tlc"])
    m.index(good, release='2026"x')   # would leave installed.json no JSON (#638)
    m.run("-backend-install", "tlc@1.0.0", status=255, says=["has a bad release"])
    check(not (m.home / "backends/tlc").exists() and m.leftovers() == [], f"left behind: {list(m.home.rglob('*'))}")
    # a directory with no installed.json is no install, odd_names, as one a crash leaves
    half = m.home / f"backends/tlc/5.0.0-{TARGET}/tlc/bin"
    half.mkdir(parents=True)
    (half / "tlc").write_text(FAKE)
    (half / "tlc").chmod(0o755)
    m.run("-backend", "tlc@5.0.0", "Spec", status=255)
    check(not m.log.exists(), "ran an install with no marker")
    # an https index may not name a file:// archive, and a bad index is no index
    m.index(good)
    m.run("-backend-install", "tlc", MANYAN_BACKENDS_INDEX="https://example.invalid/index.json", status=255, says=["cannot download"])
    (m.base / "index.json").write_text("[]")
    m.run("-backend-install", "tlc", status=255, says=["not a release index"])


def offline_and_remove(m):
    m.index(archive(m.base, "tlc", "1.0.0"))
    m.run("-backend-install", "tlc@1.0.0")
    m.index(archive(m.base, "tlc", "2.0.0"), release="20261224")
    m.run("-backend-install", "tlc@2.0.0")
    # what is installed runs with no index
    check("/2.0.0-" in m.ran("-backend", "tlc", "Spec", MANYAN_BACKENDS_INDEX=f"file://{m.base}/none.json")[0], "offline")
    m.run("-backend-remove", "tlc@2.0.0")
    check("/1.0.0-" in m.ran("-backend", "tlc", "Spec")[0], "-backend-remove tlc@2.0.0")
    m.run("-backend-remove", "tlc@2.0.0", status=255, says=["not installed"])
    m.run("-backend-remove", "tlc")
    check(m.run("-backend-list") == "", "-backend-remove tlc")


def pin(m):
    m.index(archive(m.base, "tlc", "1.0.0"), archive(m.base, "tlc", "2.0.0"))
    proj = m.base / "proj"
    (proj / "spec").mkdir(parents=True)
    (proj / "spec/Spec.tla").write_text("")
    m.run("-backend-install", "tlc@2.0.0")
    # no tlasm.json: -backend-pin makes one, as -add does
    m.run("-backend-pin", "tlc@1.0.0", cwd=proj, says=["tlc 1.0.0"])
    manifest = json.loads((proj / "tlasm.json").read_text())
    sha1 = installed_sha(m, "tlc", "1.0.0")
    check(manifest == {"tlasm": 1, "backends": {"tlc": {"version": "1.0.0", "release": "20261223", "sha256": {TARGET: sha1}}}}, manifest)
    # the pin wins over the newest installed, for a spec anywhere under the project
    check("/1.0.0-" in m.ran("-backend", "tlc", "spec/Spec", cwd=proj)[0], "the pin, from the project's root")
    check("/1.0.0-" in m.ran("-backend", "tlc", "proj/spec/Spec")[0], "the pin, from outside it")
    check("/2.0.0-" in m.ran("-backend", "tlc@2.0.0", "spec/Spec", cwd=proj)[0], "@VERSION over the pin")
    # other fields stay, and other clients' commands keep the key
    (proj / "tlasm.json").write_text(json.dumps({"tlasm": 1, "name": "p", "backends": {"tlc": "1.0.0", "other": "9"}}))
    m.run("-backend-pin", "tlc@2.0.0", cwd=proj)
    pinned = {"tlc": {"version": "2.0.0", "release": "20261223", "sha256": {TARGET: installed_sha(m, "tlc", "2.0.0")}}, "other": "9"}
    check(json.loads((proj / "tlasm.json").read_text()) == {"tlasm": 1, "name": "p", "backends": pinned}, "pin edits")
    # it takes the project's lock, as -add does, so neither loses the other's edit (#1650)
    import fcntl
    fd = os.open(proj, os.O_RDONLY)
    fcntl.flock(fd, fcntl.LOCK_EX)
    pin = subprocess.Popen([m.manyan, "-backend-pin", "tlc@2.0.0"], cwd=proj, env=m.env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    said = pin.stderr.readline()
    check("waiting for another command" in said and pin.poll() is None, f"-backend-pin of a locked project: {said}")
    os.close(fd)
    out, err = pin.communicate(timeout=120)
    check(pin.returncode == 0, f"-backend-pin once unlocked: {out}{err}")
    git = dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1", GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@x",
               GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@x")
    repo = m.base / "util"
    repo.mkdir()
    (repo / "Util.tla").write_text("---- MODULE Util ----\n====\n")
    for args in (["init", "-q"], ["add", "."], ["commit", "-qm", "c"], ["tag", "v1.0.0"]):
        subprocess.run(["git", *args], cwd=repo, env=git, check=True, capture_output=True)
    m.run("-add", f"file://{repo}", cwd=proj, says=["util"])
    check(json.loads((proj / "tlasm.json").read_text())["backends"] == pinned, "-add dropped backends")
    # another system's hash is kept only for the same release's archive (#319)
    other = {"tlc": {"version": "2.0.0", "release": "20261201", "sha256": {"other-os": "ab" * 32}}}
    (proj / "tlasm.json").write_text(json.dumps({"tlasm": 1, "backends": other}))
    m.run("-backend-pin", "tlc@2.0.0", cwd=proj)
    check(json.loads((proj / "tlasm.json").read_text())["backends"] == {"tlc": pinned["tlc"]}, "an older release's hash kept")
    m.run("-backend-pin", "nope", cwd=proj, status=255, says=["no nope"])
    (proj / "tlasm.json").write_text(json.dumps({"tlasm": 1, "backends": []}))
    m.run("-backend", "tlc", "spec/Spec", cwd=proj, status=255, says=['"backends" is not an object'])
    # a manifest that cannot be read is an error, and stays as it was (#322)
    if os.geteuid():
        kept = json.dumps({"tlasm": 1, "name": "p", "dependencies": {"util": "1"}, "x-custom": 1})
        (proj / "tlasm.json").write_text(kept)
        (proj / "tlasm.json").chmod(0)
        try:
            m.run("-backend-pin", "tlc@1.0.0", cwd=proj, status=255, says=["tlasm.json: cannot read it"])
            m.run("-backend", "tlc", "spec/Spec", cwd=proj, status=255, says=["tlasm.json: cannot read it"])
            m.run("-remove", "util", cwd=proj, status=255, says=["tlasm.json: cannot read it"])
        finally:
            (proj / "tlasm.json").chmod(0o644)
        check((proj / "tlasm.json").read_text() == kept, "an unreadable manifest was written over")


def installed_sha(m, name, version):
    return json.loads((m.home / f"backends/{name}/{version}-{TARGET}/installed.json").read_text())["sha256"]


def pin_hash(m):
    """A pin holds the archive's hash: an index that changes it is refused."""
    m.index(archive(m.base, "tlc", "1.0.0"))
    proj = m.base / "proj"
    proj.mkdir()
    (proj / "Spec.tla").write_text("")
    m.run("-backend-pin", "tlc", cwd=proj)
    sha = installed_sha(m, "tlc", "1.0.0")
    pin = json.loads((proj / "tlasm.json").read_text())["backends"]["tlc"]
    check(pin["sha256"] == {TARGET: sha}, pin)
    # the same version, rebuilt: another hash in the index
    other = {**archive(m.base, "tlc", "1.0.0"), "sha256": "1" * 64}
    m.index(other)
    m.index(other, path="releases/20261223/index.json")
    m.run("-backend", "tlc", "Spec", cwd=proj, says=["running tlc 1.0.0"])   # installed, as pinned
    m.run("-backend-remove", "tlc")
    m.run("-backend", "tlc", "Spec", cwd=proj, status=255, says=["not the pin's", "nothing installed"])
    check(not m.log.exists() and not (m.home / "backends/tlc").exists(), "installed past the pin")
    # an install of another hash than the pin's is not run
    m.index(archive(m.base, "tlc", "1.0.0"))
    m.index(archive(m.base, "tlc", "1.0.0"), path="releases/20261223/index.json")
    m.run("-backend-install", "tlc")
    (proj / "tlasm.json").write_text(json.dumps({"tlasm": 1, "backends": {"tlc": {**pin, "sha256": {TARGET: "2" * 64}}}}))
    m.run("-backend", "tlc", "Spec", cwd=proj, status=255, says=["not the pin's"])
    check(not m.log.exists(), "ran an install that is not the pin's")
    # a pin made on another system has no hash for this one: only that one is unchecked
    (proj / "tlasm.json").write_text(json.dumps({"tlasm": 1, "backends": {"tlc": {**pin, "sha256": {"other-os": "3" * 64}}}}))
    m.run("-backend", "tlc", "Spec", cwd=proj)
    m.run("-backend-pin", "tlc", cwd=proj)
    check(json.loads((proj / "tlasm.json").read_text())["backends"]["tlc"]["sha256"] == {"other-os": "3" * 64, TARGET: installed_sha(m, "tlc", "1.0.0")}, "other systems' hashes kept")


def rebuilt_release(m):
    """A pin installs its recorded release's archive after the latest release
    serves other bytes under the same name and version (#1875)."""
    (m.base / "b").mkdir()
    first = archive(m.base, "tlc", "1.0.0")
    second = archive(m.base / "b", "tlc", "1.0.0", extra=b"rebuilt")
    check(first["sha256"] != second["sha256"], "the two builds have one hash")
    m.index(first, release="20261201", path="releases/20261201/index.json")
    m.index(second, release="20261223", path="releases/20261223/index.json")
    m.index(second, release="20261223")
    proj = m.base / "proj"
    proj.mkdir()
    (proj / "Spec.tla").write_text("")
    pin = {"tlc": {"version": "1.0.0", "release": "20261201", "sha256": {TARGET: first["sha256"]}}}
    (proj / "tlasm.json").write_text(json.dumps({"tlasm": 1, "backends": pin}))
    m.run("-backend", "tlc", "Spec", cwd=proj, says=["installing tlc 1.0.0", "running tlc 1.0.0"])
    check(installed_sha(m, "tlc", "1.0.0") == first["sha256"], "not the pinned release's archive")
    check(json.loads((proj / "tlasm.json").read_text())["backends"] == pin, "the pin was rewritten")
    # with no pin, the latest release's
    m.run("-backend-remove", "tlc")
    (proj / "tlasm.json").unlink()
    m.run("-backend", "tlc", "Spec", cwd=proj, says=["installing tlc 1.0.0"])
    check(installed_sha(m, "tlc", "1.0.0") == second["sha256"], "not the latest release's archive")


def old_release(m):
    """A pin names the release that has its version, which the latest no longer does."""
    m.index(archive(m.base, "tlc", "1.0.0"))
    m.index(archive(m.base, "tlc", "0.9.0"), release="20261201", path="releases/20261201/index.json")
    proj = m.base / "proj"
    proj.mkdir()
    (proj / "Spec.tla").write_text("")
    pin = {"tlc": {"version": "0.9.0", "release": "20261201"}}
    (proj / "tlasm.json").write_text(json.dumps({"tlasm": 1, "backends": pin}))
    out = m.run("-backend", "tlc", "Spec", cwd=proj, says=["installing tlc 0.9.0", "running tlc 0.9.0"])
    check(json.loads((m.home / f"backends/tlc/0.9.0-{TARGET}/installed.json").read_text())["release"] == "20261201", "installed from the old release")
    check("/0.9.0-" in m.ran("-backend", "tlc", "Spec", cwd=proj)[0] and "installing" not in out.split("running")[1], "installed once")
    # a bare version is looked for in the latest release only; and the release is the pin's version's
    m.run("-backend-remove", "tlc")
    (proj / "tlasm.json").write_text(json.dumps({"tlasm": 1, "backends": {"tlc": "0.9.0"}}))
    m.run("-backend", "tlc", "Spec", cwd=proj, status=255, says=["no tlc 0.9.0", "tlc@1.0.0"])
    (proj / "tlasm.json").write_text(json.dumps({"tlasm": 1, "backends": pin}))
    m.run("-backend", "tlc@1.0.0", "Spec", cwd=proj, says=["running tlc 1.0.0"])
    # pinning the pinned version again takes it from the pin's release, which has it (#318)
    m.run("-backend-remove", "tlc")
    m.run("-backend-pin", "tlc@0.9.0", cwd=proj, says=["tlc 0.9.0"])
    check(json.loads((proj / "tlasm.json").read_text())["backends"]["tlc"]["release"] == "20261201", "re-pinned from the pin's release")
    (proj / "tlasm.json").write_text(json.dumps({"tlasm": 1, "backends": {"tlc": {"version": "0.9.0", "release": "../x"}}}))
    m.run("-backend-remove", "tlc")
    m.run("-backend", "tlc", "Spec", cwd=proj, status=255, says=["not a release"])
    # a bare name pins the newest version of the latest release, whatever the pin is (#977)
    m.index(archive(m.base, "tlc", "2.0.0"))
    m.index(archive(m.base, "tlc", "1.0.0"), release="20261201", path="releases/20261201/index.json")
    (proj / "tlasm.json").write_text(json.dumps({"tlasm": 1, "backends": {"tlc": {"version": "1.0.0", "release": "20261201"}}}))
    m.run("-backend-pin", "tlc", cwd=proj, says=["tlc 2.0.0"])
    pinned = json.loads((proj / "tlasm.json").read_text())["backends"]["tlc"]
    check((pinned["version"], pinned["release"]) == ("2.0.0", "20261223"), pinned)


def pin_bare(m):
    """A bare -backend-pin NAME takes the latest index's version (#1682), and
    never changes a hash the pin has (#1659)."""
    old = archive(m.base, "tlc", "1.0.0")
    m.index(old, release="20261201")
    m.run("-backend-install", "tlc")
    m.index(archive(m.base, "tlc", "2.0.0"))
    proj = m.base / "proj"
    proj.mkdir()
    pinned = lambda: json.loads((proj / "tlasm.json").read_text())["backends"]["tlc"]
    m.run("-backend-pin", "tlc", cwd=proj, says=["tlc 2.0.0"])
    check((pinned()["version"], pinned()["release"]) == ("2.0.0", "20261223"), pinned())
    # 2.0.0 uploaded again in its release
    again = {**archive(m.base, "tlc", "2.0.0"), "sha256": "1" * 64}
    m.index(again)
    m.index(again, path="releases/20261223/index.json")
    was = (proj / "tlasm.json").read_text()
    pin = pinned()["sha256"][TARGET]
    m.run("-backend-pin", "tlc", cwd=proj, status=255, says=["left as it was"])
    check((proj / "tlasm.json").read_text() == was and installed_sha(m, "tlc", "2.0.0") == pin, "installed or pinned over the pin")
    m.run("-backend-remove", "tlc@2.0.0")
    m.run("-backend-pin", "tlc", cwd=proj, status=255, says=["not the pin's", "nothing installed"])
    check((proj / "tlasm.json").read_text() == was and not (m.home / f"backends/tlc/2.0.0-{TARGET}").exists(), "installed past the pin")
    # no index: the installed archive, unless it is not the pin's
    offline = dict(MANYAN_BACKENDS_INDEX=f"file://{m.base}/none.json", MANYAN_BACKENDS_RELEASES=f"file://{m.base}/none")
    m.index(archive(m.base, "tlc", "2.0.0"))
    m.run("-backend-install", "tlc")
    (proj / "tlasm.json").write_text(was.replace(pin, "2" * 64))
    other = (proj / "tlasm.json").read_text()
    m.run("-backend-pin", "tlc", cwd=proj, status=255, says=["left as it was"], **offline)
    check((proj / "tlasm.json").read_text() == other, "a hash was changed offline")
    (proj / "tlasm.json").unlink()
    m.run("-backend-pin", "tlc", cwd=proj, says=["tlc 2.0.0", "only " + TARGET], **offline)


def pin_every_system(m):
    """-backend-pin writes each system's hash, keeps those it has, and a run
    says what a pin leaves unchecked (#951)."""
    here = archive(m.base, "tlc", "1.0.0")
    linux = {**here, "target": "other-os", "sha256": "a" * 64}
    m.index(here, linux)
    proj = m.base / "proj"
    proj.mkdir()
    (proj / "Spec.tla").write_text("")
    pinned = lambda: json.loads((proj / "tlasm.json").read_text())["backends"]["tlc"]
    (proj / "tlasm.json").write_text(json.dumps({"tlasm": 1, "backends": {"tlc": "1.0.0"}}))
    out = m.run("-backend", "tlc", "Spec", cwd=proj, says=["tlc 1.0.0 pin has no release; run `manyan -backend-pin tlc@1.0.0` to complete it"])
    check(out.count("to complete it") == 1 and pinned() == "1.0.0", "a run warns once, and writes nothing")
    m.run("-backend-pin", "tlc@1.0.0", cwd=proj)
    check(pinned() == {"version": "1.0.0", "release": "20261223", "sha256": {TARGET: here["sha256"], "other-os": "a" * 64}}, pinned())
    check("to complete it" not in m.run("-backend", "tlc", "Spec", cwd=proj), "a complete pin warns")
    (proj / "tlasm.json").write_text(json.dumps({"tlasm": 1, "backends": {"tlc": {**pinned(), "sha256": {"other-os": "a" * 64}}}}))
    m.run("-backend", "tlc", "Spec", cwd=proj, says=[f"tlc 1.0.0 pin has no hash for {TARGET}"])
    # another system's archive changed in the release: the pin stays as it was
    m.index(here, {**linux, "sha256": "b" * 64})
    kept = (proj / "tlasm.json").read_text()
    m.run("-backend-pin", "tlc", cwd=proj, status=255, says=["tlc 1.0.0 for other-os has SHA-256 " + "b" * 64, "left as it was"])
    check((proj / "tlasm.json").read_text() == kept, "a hash was changed")
    # with no index, an installed checker is still pinned, for this system
    (proj / "tlasm.json").unlink()
    m.run("-backend-pin", "tlc@1.0.0", cwd=proj, says=["only " + TARGET], MANYAN_BACKENDS_INDEX=f"file://{m.base}/none.json",
          MANYAN_BACKENDS_RELEASES=f"file://{m.base}/none")
    check(pinned()["sha256"] == {TARGET: here["sha256"]}, pinned())


def versions_file(m):
    """A version the latest release no longer has is found by versions.json (#951)."""
    old = archive(m.base, "tlc", "0.9.0")
    m.index(old, release="20261201", path="releases/20261201/index.json")
    m.index(archive(m.base, "tlc", "1.0.0"))
    proj = m.base / "proj"
    proj.mkdir()
    (proj / "Spec.tla").write_text("")
    (proj / "tlasm.json").write_text(json.dumps({"tlasm": 1, "backends": {"tlc": "0.9.0"}}))
    m.run("-backend", "tlc", "Spec", cwd=proj, status=255, says=["no tlc 0.9.0", "manyan -backend-pin tlc@1.0.0", "cannot read file://", "versions.json"])
    listed = {"release": "20261201", "sha256": {TARGET: old["sha256"]}}
    (m.base / "versions.json").write_text(json.dumps({"format": 1, "checkers": {"tlc": {"0.9.0": [listed]}}}))
    m.run("-backend", "tlc", "Spec", cwd=proj, says=["installing tlc 0.9.0", "running tlc 0.9.0"])
    m.run("-backend-remove", "tlc")
    m.run("-backend-install", "tlc@0.9.0", says=["installing tlc 0.9.0"])
    m.run("-backend-remove", "tlc")
    m.run("-backend-install", "tlc@0.8.0", status=255, says=["no tlc 0.8.0"])
    (m.base / "versions.json").write_text("{")
    m.run("-backend", "tlc", "Spec", cwd=proj, status=255, says=["no tlc 0.9.0", "cannot read file://"])


def list_all(m):
    """-backend-list -all lists every version versions.json has for this
    system, newest first, and marks the installed ones (#1873)."""
    m.index(archive(m.base, "tlc", "1.10.0"))
    built = lambda *targets: [{"release": "20261201", "sha256": {t: "a" * 64 for t in targets}}]
    versions = {"1.10.0": built(TARGET), "1.9.0": built(TARGET), "1.8.0": built(TARGET), "1.8.0-pre+26dcc43": built(TARGET, "other-os"),
                "0.1.0": built("other-os")}
    (m.base / "versions.json").write_text(json.dumps({"format": 1, "checkers": {"tlc": versions, "none-here": {"1.0.0": built("other-os")}}}))
    m.run("-backend-install", "tlc")
    out = m.run("-backend-list", "-all")
    check(out == "tlc 1.10.0 (installed)\ntlc 1.9.0\ntlc 1.8.0\ntlc 1.8.0-pre+26dcc43\n", out)
    (m.base / "versions.json").unlink()
    out = m.run("-backend-list", "-all", says=["versions.json", "latest release's versions only", "tlc 1.10.0 (installed)"])
    check("1.9.0" not in out, out)


def other_systems(m):
    """A version with builds for other systems only says which (#1986), by the
    index, versions.json, registry.json or a named registry, and installs nothing."""
    theirs = archive(m.base, "tlc", "1.0.0")
    mine = archive(m.base, "tlc", "2.0.0")
    builds = [{**theirs, "target": t} for t in ("other-b", "other-a")]
    says = [f"tlc 1.0.0 is not available for {TARGET}; it is available for other-a, other-b\n"]
    m.index(mine, *builds)
    m.run("-backend-install", "tlc@1.0.0", status=255, says=says)
    m.index(mine)
    listed = {"release": "20261201", "sha256": {b["target"]: b["sha256"] for b in builds}}
    (m.base / "versions.json").write_text(json.dumps({"format": 1, "checkers": {"tlc": {"1.0.0": [listed]}}}))
    m.run("-backend-install", "tlc@1.0.0", status=255, says=says)
    (m.base / "versions.json").unlink()
    (m.base / "registry.json").write_text(json.dumps({"format": 1, "artifacts": builds}))
    m.run("-backend-install", "tlc@1.0.0", status=255, says=says)
    (m.base / "reg").mkdir()
    named = [{**b, "format": "tar.gz", "path": "tlc/bin/tlc", "run": ["{module}"]} for b in builds]
    (m.base / "reg/registry.json").write_text(json.dumps({"format": 1, "artifacts": named}))
    m.run("-backend-install", "tlc@1.0.0", status=255, says=says, MANYAN_BACKENDS_REGISTRY=f"file://{m.base}/reg/")
    check(not (m.home / "backends/tlc").exists(), "something was installed")
    # a version nobody has is still said as before
    m.run("-backend-install", "tlc@0.1.0", status=255, says=["0.1.0"])


def registry(m):
    """registry.json lists every build (#1756): a version the latest index lacks
    is taken from it, a build of our own before an upstream's listed later; a
    pin's SHA-256 picks any; an upstream's tarball or binary installs and runs."""
    releases = m.base / "releases"

    def hosted(release, version, extra=b""):
        where = releases / release
        where.mkdir(parents=True, exist_ok=True)
        e = archive(where, "tlc", version, extra=extra)
        return {**e, "format": "tar.gz", "path": "tlc/bin/tlc", "run": ["{module}"]}

    def upstream(name, version, path, extra=(), binary=False, run=("-up", "{module}")):
        file = m.base / f"up-{name}-{version}"
        if binary:
            file.write_bytes(FAKE.encode())
        else:
            with tarfile.open(file, "w:gz") as tar:
                for member, data in [(path, FAKE.encode()), *extra]:
                    info = tarfile.TarInfo(member)
                    info.size, info.mode = len(data), 0o755
                    tar.addfile(info, io.BytesIO(data))
        return {"checker": name, "version": version, "target": TARGET, "url": f"file://{file}",
                "sha256": hashlib.sha256(file.read_bytes()).hexdigest(),
                "format": "binary" if binary else "tar.gz", "path": "" if binary else path, "run": list(run)}

    old, rebuilt = hosted("20261101", "1.0.0"), hosted("20261102", "1.0.0", extra=b"rebuilt")
    theirs = upstream("tlc", "1.0.0", "tlc-up/tlc")
    latest = hosted("20261223", "2.0.0")
    root = upstream("warp", "0.1.0", "warp", extra=[("LICENSE", b"l")])
    bare = upstream("bare", "0.2.0", "", binary=True)
    other = {**theirs, "target": "other-os", "sha256": "a" * 64}
    builds = [old, rebuilt, theirs, other, latest, root, bare, {**hosted("20261224", "2.0.0", extra=b"later"), "version": "2.0.0"}]
    m.index(latest)
    (m.base / "registry.json").write_text(json.dumps({"format": 1, "artifacts": builds}))
    installed = lambda name, version: json.loads((m.home / f"backends/{name}/{version}-{TARGET}/installed.json").read_text())

    # the latest index's build, though the registry lists a later one
    m.run("-backend-install", "tlc@2.0.0")
    check(installed("tlc", "2.0.0")["sha256"] == latest["sha256"], "not the latest index's build")
    # one it lacks: the last of our own, not the upstream's after it
    m.run("-backend-install", "tlc@1.0.0")
    got = installed("tlc", "1.0.0")
    check((got["sha256"], got["release"]) == (rebuilt["sha256"], "20261102"), got)
    out = m.run("-backend-list", "-all")
    check(out == "bare 0.2.0\ntlc 2.0.0 (installed)\ntlc 1.0.0 (installed)\nwarp 0.1.0\n", out)

    proj = m.base / "proj"
    proj.mkdir()
    (proj / "Spec.tla").write_text("")
    pin = lambda e, release: (proj / "tlasm.json").write_text(json.dumps({"tlasm": 1, "backends": {"tlc": {"version": "1.0.0", "release": release, "sha256": {TARGET: e["sha256"]}}}}))
    # a pin's hash picks an older build, or an upstream's
    for e, release in ((old, "20261101"), (theirs, "upstream")):
        m.run("-backend-remove", "tlc")
        pin(e, release)
        m.run("-backend", "tlc", "Spec", cwd=proj, says=["installing tlc 1.0.0", "running tlc 1.0.0"])
        got = installed("tlc", "1.0.0")
        check((got["sha256"], got["release"]) == (e["sha256"], release), got)
    path, args = m.ran("-backend", "tlc", "Spec", cwd=proj)
    check(path.endswith("/tlc/tlc-up/tlc") and "Spec" in args, (path, args))
    # pinned again, with the other system's upstream hash
    m.run("-backend-pin", "tlc@1.0.0", cwd=proj)
    got = json.loads((proj / "tlasm.json").read_text())["backends"]["tlc"]
    check(got == {"version": "1.0.0", "release": "upstream", "sha256": {TARGET: theirs["sha256"], "other-os": "a" * 64}}, got)

    # a file at the archive's root, and a bare binary; installed, they run with no network
    for name, version, program in (("warp", "0.1.0", "warp"), ("bare", "0.2.0", "program")):
        m.run("-backend-install", f"{name}@{version}")
        offline = {"MANYAN_BACKENDS_INDEX": f"file://{m.base}/none.json", "MANYAN_BACKENDS_RELEASES": f"file://{m.base}/none"}
        path, args = m.ran("-backend", f"{name}@{version}", "Spec", cwd=proj, **offline)
        check(path.endswith(f"/{name}/{program}") and args[0] == "-up", (path, args))

    # a path or a member that leaves its directory
    for i, bad in enumerate([{**upstream("out", "1", "out"), "path": "../out"}, upstream("out", "2", "p", extra=[("../escape", b"x")])]):
        (m.base / "registry.json").write_text(json.dumps({"format": 1, "artifacts": [bad]}))
        m.run("-backend-install", f"out@{i + 1}", status=255)
        check(not (m.home / "backends/out").exists() and not list(m.home.rglob("escape")), "installed past its directory")
    check(not m.leftovers(), m.leftovers())


def registry_skipped(m):
    """A version in registry.json's "skipped" says why it is not available, one
    line whatever the reason holds, and exits non-zero; a version in neither
    list is still unknown (#1998). With the registry's "latest" or without."""
    m.index(archive(m.base, "tlc", "1.0.0"))
    skipped = [{"checker": "tlc", "version": "0.9.0", "reason": "no upstream release file"},
               {"checker": "tlc", "version": "0.8.0", "reason": "needs\x1b[31m red\nmanyan: fake line\x9b\u009b\x7f"},
               {"checker": "tlc", "version": "", "reason": "an entry without a version"},
               {"checker": "tlc", "version": "0.6.0"}]
    proj = m.base / "proj"
    proj.mkdir()
    (proj / "Spec.tla").write_text("")
    for latest in ({}, {"latest": {"tlc": "1.0.0"}}):
        (m.base / "registry.json").write_text(json.dumps({"format": 1, "artifacts": [], "skipped": skipped, **latest}))
        for args in (("-backend-install", "tlc@{}"), ("-backend-pin", "tlc@{}"), ("-backend", "tlc@{}", "Spec")):
            run = lambda version, **kw: m.run(*[a.format(version) for a in args], cwd=proj, status=255, **kw)
            out = run("0.9.0")
            check(out.endswith("manyan: tlc 0.9.0 is not available: no upstream release file\n"), (latest, args, out))
            out = run("0.8.0")
            want = "manyan: tlc 0.8.0 is not available: needs [31m red manyan: fake line     \n"
            check(out.endswith(want) and out.count("fake line") == 1 and not any(c in out for c in "\x1b\x9b\x7f"), (latest, args, out))
            for version in ("0.7.0", "0.6.0"):   # in neither list, or an entry not read
                out = run(version)
                check("not available" not in out and not (proj / "tlasm.json").exists(), (latest, args, version, out))
    # an older client's registry has no "skipped"
    (m.base / "registry.json").write_text(json.dumps({"format": 1, "artifacts": []}))
    out = m.run("-backend-install", "tlc@0.9.0", status=255)
    check("not available" not in out and "no tlc 0.9.0" in out, out)
    check(not m.leftovers(), m.leftovers())


TRACE = """Error: Invariant Inv is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ b = FALSE
/\\ f = (p1 :> 0 @@ p2 :> 0)
/\\ n = 0
/\\ r = [b |-> "x y", a |-> 0]
/\\ s = {}
/\\ t = <<1, "a">>

State 2: <Next line 7, col 9 to line 9, col 63 of module Spec>
/\\ b = TRUE
/\\ f = (p1 :> 1 @@ p2 :> 0)
/\\ n = -1
/\\ r = [b |-> "x y",
  a |-> 1]
/\\ s = {0, 1}
/\\ t = <<0, "a">>

"""


def length_bound(m):
    """-length with a checker that takes TLC's command line: the constraint it is given, and the summary that says bounded."""
    standard(m)
    m.run("-backend-install", "tlc"), m.run("-backend-install", "tlc-rs"), m.run("-backend-install", "dive")
    (m.base / "Spec.tla").write_text("")
    (m.base / "Spec.cfg").write_text("INIT Init\nNEXT Next\n")
    (m.base / "Other.cfg").write_text("SPECIFICATION Spec\n")
    # a module of its own beside a link to the spec's, and the configuration with the constraint added
    m.run("-backend", "tlc", "-length", "3", "-workers", "2", "Spec")
    path, got = m.argv()
    scratch = got[3]
    check(got == ["-workers", "2", "-metadir", scratch, "-config", f"{scratch}/ManyanLength.cfg", f"{scratch}/ManyanLength"] and scratch.startswith(str(m.base)), got)
    module = Path(f"{m.log}.module").read_text()
    check(module == '---- MODULE ManyanLength ----\nEXTENDS Spec, TLC\nManyanSteps == TLCGet("level") < 3\n====\n', module)
    check(Path(f"{m.log}.cfg").read_text() == "INIT Init\nNEXT Next\n\nACTION_CONSTRAINT ManyanSteps\n", Path(f"{m.log}.cfg").read_text())
    check("Spec.tla" in Path(f"{m.log}.modules").read_text() and "ManyanLength.tla" in Path(f"{m.log}.modules").read_text(), "the spec is linked beside the module")
    check(list(m.base.glob(".tmp-*")) == [], "the scratch directory is gone")
    # the user's configuration is the one added to, -length in any place
    m.run("-backend", "tlc-rs", "-config", "Other.cfg", "-length", "5", "Spec")
    path, got = m.argv()
    scratch = got[3]
    check(got == ["-config", f"{scratch}/ManyanLength.cfg", "-metadir", scratch, f"{scratch}/ManyanLength"], got)
    check(Path(f"{m.log}.cfg").read_text() == "SPECIFICATION Spec\n\nACTION_CONSTRAINT ManyanSteps\n" and "< 5" in Path(f"{m.log}.module").read_text(), "Other.cfg")
    # a bound TLC cannot give, and one that is not a number, run nothing
    for bad in ("0", "-1", "x", "3x", ""):
        m.run("-backend", "tlc", "-length", bad, "Spec", status=255, says=["-length takes"])
        check(not m.log.exists(), f"-length {bad!r} ran the checker")
    m.run("-backend", "tlc", "-length", status=255, says=["no module"])
    m.run("-backend", "dive", "-length", "3", "Spec", status=255, says=["no counterpart of -length"])
    # its summary says the search was bounded, and a violation says nothing of it
    done = "Model checking completed. No error has been found."
    out = m.run("-backend", "tlc", "-length", "3", "Spec", FAKE_OUT=done)
    check("No error has been found in the bounded search: behaviors of up to 3 steps.\n" in out and done not in out, out)
    check(done in m.run("-backend", "tlc", "Spec", FAKE_OUT=done), "no -length, TLC's own line")
    out = m.run("-backend", "tlc", "-length", "3", "Spec", status=12, FAKE_STATUS="12", FAKE_OUT="Error: Invariant Inv is violated.\n" + done + " x")
    check("bounded" not in out and done + " x" in out, out)


def run_dir_itf(m):
    """-run-dir with a checker that takes TLC's command line: the counterexample it prints, as ITF."""
    standard(m)
    m.run("-backend-install", "tlc"), m.run("-backend-install", "tlc-rs"), m.run("-backend-install", "dive")
    (m.base / "Spec.tla").write_text("")
    m.run("-backend", "dive", "-run-dir", "d", "Spec", status=255, says=["no counterpart of -run-dir"])
    # -run-dir: the counterexample as ITF; the checker's output and status are its own
    run_dir = m.base / "run"
    out = m.run("-backend", "tlc", "-run-dir", "run", "Spec", status=12, FAKE_STATUS="12", FAKE_OUT=TRACE + "2 states generated.")
    check("State 2: <Next" in out and "2 states generated." in out, "the checker's output goes on")
    check(sorted(p.name for p in run_dir.iterdir()) == ["violation.itf.json", "violation1.itf.json"], sorted(p.name for p in run_dir.iterdir()))
    doc = itf_check.validate(json.loads((run_dir / "violation.itf.json").read_text()))
    check(doc == json.loads((run_dir / "violation1.itf.json").read_text()), "both files")
    check(doc["vars"] == ["b", "f", "n", "r", "s", "t"] and "loop" not in doc, doc["vars"])
    check(itf_check.states(doc) == [
        {"b": False, "f": {"#map": [["p1", {"#bigint": "0"}], ["p2", {"#bigint": "0"}]]}, "n": {"#bigint": "0"}, "r": {"a": {"#bigint": "0"}, "b": "x y"}, "s": {"#set": []}, "t": [{"#bigint": "1"}, "a"]},
        {"b": True, "f": {"#map": [["p1", {"#bigint": "1"}], ["p2", {"#bigint": "0"}]]}, "n": {"#bigint": "-1"}, "r": {"a": {"#bigint": "1"}, "b": "x y"}, "s": {"#set": [{"#bigint": "0"}, {"#bigint": "1"}]}, "t": [{"#bigint": "0"}, "a"]}],
        itf_check.states(doc))
    # a lasso goes back to its state, a stutter to the last; one variable has no /\\ before it; a deadlock is violation0; a state at the start
    lasso = "Error: Temporal property P was violated.\n\nError: The following behavior constitutes a counter-example:\n\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next line 5>\nx = 1\n\nState 3: <Next line 5>\nx = 2\n\nBack to state 2: <Next line 5>\n\nFinished checking"
    for text, status, index, loop, n in [(lasso, 13, "violation1", 1, 3), (lasso.replace("Back to state 2: <Next line 5>", "State 4: Stuttering"), 13, "violation1", 2, 3),
                                         (lasso.replace("Error: Temporal property P was violated.", "Error: Deadlock reached.").replace("The following behavior constitutes a counter-example:", "The behavior up to this point is:").replace("Back to state 2: <Next line 5>\n\n", ""), 11, "violation0", None, 3),
                                         ("Error: Invariant I is violated by the initial state:\nx = 3\n\nFinished in 01s", 12, "violation1", None, 1)]:
        shutil.rmtree(run_dir, ignore_errors=True)
        m.run("-backend", "tlc-rs", "-run-dir", "run", "Spec", status=status, FAKE_STATUS=str(status), FAKE_OUT=text)
        doc = itf_check.validate(json.loads((run_dir / f"{index}.itf.json").read_text()))
        check(doc.get("loop") == loop and len(doc["states"]) == n and doc["vars"] == ["x"] and (run_dir / "violation.itf.json").exists(), (doc, text))
    # a set TLC prints as an interval is a set
    shutil.rmtree(run_dir, ignore_errors=True)
    m.run("-backend", "tlc", "-run-dir", "run", "Spec", status=12, FAKE_STATUS="12", FAKE_OUT="Error: Invariant I is violated by the initial state:\n/\\ s = 1..3\n/\\ e = 2..1\n")
    doc = itf_check.validate(json.loads((run_dir / "violation.itf.json").read_text()))
    check(itf_check.states(doc) == [{"e": {"#set": []}, "s": {"#set": [{"#bigint": str(i)} for i in (1, 2, 3)]}}], doc)
    # no counterexample, no file; text that cannot be read is said, and the status stays the checker's
    shutil.rmtree(run_dir)
    m.run("-backend", "tlc", "-run-dir", "run", "Spec", status=0, FAKE_OUT="Model checking completed.")
    m.run("-backend", "tlc", "-run-dir", "run", "Spec", status=12, FAKE_STATUS="12", FAKE_OUT="Error: Invariant Inv is violated.")
    check(not run_dir.exists(), "no counterexample, no directory")
    for garbled, why in [("State 1: <Initial predicate>\n/\\ x = @@\n", "a value it does not know"), ("State 1: <Initial predicate>\n/\\ x = {1, 2\n", "a collection that is not closed"),
                         ("State 1: <Initial predicate>\n/\\ x = 99999999999999999999\n", "a number past 64 bits"), ("State 1: <Initial predicate>\n/\\ x = 1 2\n", "text after a value"),
                         ("State 1: <Initial predicate>\n/\\ x = 1\n\nState 2: <A>\n/\\ y = 1\n", "a state that does not have the variables of the first")]:
        out = m.run("-backend", "tlc", "-run-dir", "run", "Spec", status=12, FAKE_STATUS="12", FAKE_OUT="Error: The behavior up to this point is:\n" + garbled)
        check(f"the counterexample is not written to run: the text of tlc has {why}" in out and not run_dir.exists(), (why, out))
    # in the spec's directory, -run-dir is the user's, not the spec's
    (m.base / "proj").mkdir()
    (m.base / "proj" / "Spec.tla").write_text("")
    m.run("-backend", "tlc", "-run-dir", "out", "proj/Spec", status=12, FAKE_STATUS="12", FAKE_OUT=lasso)
    check((m.base / "out" / "violation.itf.json").exists() and not (m.base / "proj" / "out").exists(), "-run-dir is from where manyan was run")




def net_length(manyan, base, env):
    """The real checkers on a counter that violates at step 5: -length 3 and 4 pass, saying so; -length 5 finds it."""
    spec = "---- MODULE Count ----\nEXTENDS Naturals\nVARIABLE\n  \\* @type: Int;\n  n\nInit == n = 0\nNext == n' = n + 1\nInv == n < 5\n====\n"
    (base / "Count.tla").write_text(spec)
    (base / "Count.cfg").write_text("INIT Init\nNEXT Next\nINVARIANT Inv\n")
    (base / "Wide.tla").write_text("---- MODULE Wide ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x' \\in 0..299 /\\ y' = y + 1\n====\n")
    (base / "Wide.cfg").write_text("INIT Init\nNEXT Next\n")
    for checker in ("tlc", "tlc-rs", "bbcvc-tla-rs"):
        for n in (3, 4):
            p = subprocess.run([manyan, "-backend", checker, "-length", str(n), "-config", "Count.cfg", "Count"], cwd=base, env=env, capture_output=True, text=True, timeout=900)
            check(p.returncode == 0 and f"No error has been found in the bounded search: behaviors of up to {n} steps." in p.stdout
                  and not re.search(r"No error has been found(?! in the bounded)", p.stdout), f"{checker} -length {n}: {p.returncode}\n{p.stdout[-1500:]}{p.stderr[-1500:]}")
        for n in (5, 9):
            p = subprocess.run([manyan, "-backend", checker, "-length", str(n), "-config", "Count.cfg", "Count"], cwd=base, env=env, capture_output=True, text=True, timeout=900)
            check(p.returncode == 12 and "Invariant Inv is violated." in p.stdout and "State 6:" in p.stdout and "State 7:" not in p.stdout, f"{checker} -length {n}: {p.returncode}\n{p.stdout[-1500:]}{p.stderr[-1500:]}")
        p = subprocess.run([manyan, "-backend", checker, "-length", "3", "-config", "Wide.cfg", "Wide"], cwd=base, env=env, capture_output=True, text=True, timeout=900)
        check(p.returncode == 0 and "180301 states generated, 601 distinct states found" in p.stdout, f"{checker}: Wide -length 3 visits the states Manyan's search does:\n{p.stdout[-1500:]}{p.stderr[-1500:]}")
        print(f"{checker}: -length 3 and 4 pass and say bounded, 5 finds it, and 3 visits the states Manyan's search does", flush=True)


def net_itf(manyan, base, env):
    """The real checkers on a counter that violates at step 5: each writes its counterexample as ITF, the same states
    as Manyan's own search writes; Apalache writes its own, which is left as it is."""
    spec = "---- MODULE Count ----\nEXTENDS Naturals\nVARIABLE\n  \\* @type: Int;\n  n\nInit == n = 0\nNext == n' = n + 1\nInv == n < 5\n====\n"
    (base / "Count.tla").write_text(spec)
    (base / "Count.cfg").write_text("INIT Init\nNEXT Next\nINVARIANT Inv\n")
    own = subprocess.run([manyan, "-run-dir", "own", "-config", "Count.cfg", "Count"], cwd=base, env=env, capture_output=True, text=True, timeout=300)
    check(own.returncode == 12, own.stdout)
    want = itf_check.states(itf_check.validate(json.loads((base / "own" / "violation.itf.json").read_text())))
    check(len(want) == 6 and want[5] == {"n": {"#bigint": "5"}}, want)
    for checker in ("tlc", "tlc-rs", "bbcvc-tla-rs"):
        p = subprocess.run([manyan, "-backend", checker, "-run-dir", f"run-{checker}", "-config", "Count.cfg", "Count"], cwd=base, env=env, capture_output=True, text=True, timeout=900)
        check(p.returncode == 12 and "Invariant Inv is violated." in p.stdout, f"{checker}: {p.returncode}\n{p.stdout[-1500:]}{p.stderr[-1500:]}")
        doc = itf_check.validate(json.loads((base / f"run-{checker}" / "violation.itf.json").read_text()))
        check(itf_check.states(doc) == want, f"{checker}: its ITF is not Manyan's: {doc}")
        print(f"{checker}: its ITF is Manyan's", flush=True)
    p = subprocess.run([manyan, "-backend", "apalache", "-length", "10", "-run-dir", "run-apalache", "-config", "Count.cfg", "Count"], cwd=base, env=env, capture_output=True, text=True, timeout=900)
    check(p.returncode == 12, f"apalache: {p.returncode}\n{p.stdout[-1500:]}{p.stderr[-1500:]}")
    doc = itf_check.validate(json.loads((base / "run-apalache" / "violation.itf.json").read_text()))
    check(itf_check.states(doc) == want and doc["#meta"]["description"].startswith("Created by Apalache"), f"apalache's ITF: {doc}")
    print("apalache: its own ITF, as it wrote it, with the states of Manyan's", flush=True)


def net(manyan, base):
    """The real release: TLC, Apalache, tlc-rs and bbcvc-tla-rs, each on a
    good spec, a violated invariant and a deadlock, with the statuses
    docs/backends.md gives (Apalache's deadlock is 11, as Manyan reads it);
    then the checkers that find tlasm_modules, from a project's parent."""
    base.mkdir()
    spec = "---- MODULE %s ----\nEXTENDS Naturals\nVARIABLE\n  \\* @type: Int;\n  x\nInit == x = 0\nNext == %s\nInv == x < %d\n====\n"
    for name, nxt, bound in ("Ok", "x' = (x + 1) % 3", 3), ("Bad", "x' = (x + 1) % 3", 2), ("Dead", "x < 1 /\\ x' = x + 1", 9):
        (base / (name + ".tla")).write_text(spec % (name, nxt, bound))
        (base / (name + ".cfg")).write_text("INIT Init\nNEXT Next\nINVARIANT Inv\n")
    env = {k: v for k, v in os.environ.items() if k != "MANYAN_BACKENDS_INDEX"}
    env["MANYAN_HOME"] = str(base / "home")
    for checker in ("tlc-rs", "tlc", "bbcvc-tla-rs", "apalache"):
        for name, want in ("Ok", 0), ("Bad", 12), ("Dead", 11):
            p = subprocess.run([manyan, "-backend", checker, name], cwd=base, env=env, capture_output=True, text=True,
                               timeout=900)
            check(p.returncode == want, f"{checker} {name}: exit {p.returncode}, not {want}:\n{p.stdout[-2000:]}{p.stderr[-2000:]}")
        check((base / "home/backends" / checker).is_dir(), f"{checker} was not installed")
        print(f"{checker}: Ok 0, Bad 12, Dead 11", flush=True)
    net_length(manyan, base, env)
    net_itf(manyan, base, env)
    # a project whose spec EXTENDS a module only tlasm_modules has, checked from its parent directory (#2075, #2076):
    # each checker's verdict, 12 for a violation (tlaplus-mc-standalone#99 wraps those that exit 1)
    project = base / "project"
    (project / "tlasm_modules").mkdir(parents=True)
    (project / "tlasm.json").write_text(json.dumps({"tlasm": 1}))
    (project / "tlasm_modules" / "Lib.tla").write_text("---- MODULE Lib ----\nFoo == 1\n====\n")
    for name in "Ok", "Bad":
        (project / (name + ".tla")).write_text((base / (name + ".tla")).read_text().replace("EXTENDS Naturals", "EXTENDS Naturals, Lib").replace("Inv == ", "Inv == Foo = 1 /\\ "))
        (project / (name + ".cfg")).write_text("INIT Init\nNEXT Next\nINVARIANT Inv\n")
    for checker in "tlc", "tlc-rs", "apalache", "stla", "tlac", "tlc-static", "irontla", "tla-ts", "tlaplusplus", "tla-rs", "moon-tla":
        for name, want in ("Ok", 0), ("Bad", 12):
            p = subprocess.run([manyan, "-backend", checker, f"project/{name}"], cwd=base, env=env, capture_output=True, text=True, timeout=900)
            if re.search(rf"(has no {checker} \S+|no registry lists {checker}) for {TARGET}$", p.stderr, re.M):   # the release has no build for this system
                break
            check(p.returncode == want, f"{checker} project/{name}: exit {p.returncode}, not {want}:\n{p.stdout[-2000:]}{p.stderr[-2000:]}")
        else:
            print(f"{checker}: from the parent directory, Ok 0, Bad 12", flush=True)
            continue
        print(f"{checker}: no release for {TARGET}", flush=True)


def removal_stopped(m):
    """A removal stopped part-way leaves no install behind (#669)."""
    standard(m)
    m.run("-backend-install", "tlc")
    shim = m.base / "shim"
    shim.mkdir()
    (shim / "rm").write_text('#!/bin/sh\nfor a; do :; done\nfind "$a" -type d -name bin -exec /bin/rm -rf {} +\nkill -TERM $PPID\n')
    (shim / "rm").chmod(0o755)
    subprocess.run([m.manyan, "-backend-remove", "tlc"], cwd=m.base, env={**m.env, "PATH": f"{shim}:{m.env['PATH']}"},
                   capture_output=True, timeout=60)
    check(not m.run("-backend-list").strip(), "a half removal is still listed")
    m.run("-backend-install", "tlc", says=["installing"])


def races_and_removal(m):
    """Installs of one version at once all succeed (#320); a removal that fails says so (#321)."""
    standard(m)
    for _ in range(8):
        ps = [subprocess.Popen([m.manyan, "-backend-install", "tlc@1.0.0"], env=m.env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True) for _ in range(4)]
        outs = [(p.communicate(timeout=120)[0], p.returncode) for p in ps]
        check(all(s == 0 for _, s in outs), f"concurrent installs: {outs}")
        m.run("-backend-remove", "tlc@1.0.0")
    # a checker's read-only tree is removed; one that cannot be is an error, not a success
    m.run("-backend-install", "tlc@1.0.0")
    where = m.home / f"backends/tlc/1.0.0-{TARGET}"
    (where / "tlc/bin").chmod(0o555)
    m.run("-backend-remove", "tlc@1.0.0")
    check(not where.exists(), "a read-only install was left")
    if os.geteuid():
        m.run("-backend-install", "tlc@1.0.0")
        (m.home / "backends/tlc").chmod(0o555)
        try:
            m.run("-backend-remove", "tlc@1.0.0", status=255, says=["cannot remove"])
        finally:
            (m.home / "backends/tlc").chmod(0o755)
        m.run("-backend-remove", "tlc@1.0.0")
        m.run("-backend-install", "tlc@1.0.0")


def removed_between_checks(m):
    """An install that is gone by the second look is still the answer of the first (#667)."""
    entry = archive(m.base, "tlc", "1.0.0")
    m.index(entry)
    where = m.home / f"backends/tlc/1.0.0-{TARGET}"
    where.mkdir(parents=True)
    fifo = where / "installed.json"   # each read of it waits for us: we say what it holds
    os.mkfifo(fifo)
    marker = json.dumps({"checker": "tlc", "version": "1.0.0", "release": "20261223", "sha256": entry["sha256"]})
    p = subprocess.Popen([m.manyan, "-backend-install", "tlc@1.0.0"], env=m.env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    def say(text):
        with open(fifo, "w") as f:   # waits for a reader
            f.write(text)
    say(marker)   # the first look finds the install
    second = threading.Thread(target=say, args=("",), daemon=True)   # a second finds it removed
    second.start()
    out = p.communicate(timeout=120)[0]
    if second.is_alive():   # the fix looks once
        fd = os.open(fifo, os.O_RDONLY | os.O_NONBLOCK)   # held until it has opened, however late
        second.join()
        os.close(fd)
    check(p.returncode == 0 and "tlc 1.0.0" in out, f"an install removed between two looks: exit {p.returncode}:\n{out}")


def no_tar(m):
    """With the libraries linked, an install runs no curl and no tar (#1666)."""
    m.index(archive(m.base, "tlc", "1.0.0"), archive(m.base, "stray", "1.0.0"))
    path = Path(m.base / f"stray-1.0.0-{TARGET}.tar.gz")
    with tarfile.open(path, "w:gz") as t:
        t.addfile(tarfile.TarInfo("stray/bin/stray"))
        t.addfile(tarfile.TarInfo("beside"))
    index = json.loads((m.base / "index.json").read_text())
    index["artifacts"][1]["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    (m.base / "index.json").write_text(json.dumps(index))
    tools = m.base / "bin"
    tools.mkdir()
    for tool in ("chmod", "rm"):
        os.symlink(shutil.which(tool), tools / tool)
    r = subprocess.run([m.manyan, "-backend-install", "tlc"], env=dict(m.env, PATH=str(tools)), capture_output=True, text=True, timeout=600)
    if "cannot run curl" in r.stdout + r.stderr:
        return   # a build without the libraries runs curl and tar
    check(r.returncode == 0, f"-backend-install with no tar: exit {r.returncode}:\n{r.stdout}{r.stderr}")
    check(os.access(m.home / f"backends/tlc/1.0.0-{TARGET}/tlc/bin/tlc", os.X_OK), "the checker is not installed")
    m.run("-backend-install", "stray", status=255, says=["outside of stray/"], PATH=str(tools))
    check(m.leftovers() == [], m.leftovers())


def unsafe_entries(m):
    """A link that leads outside the install, by whatever way, or a FIFO is
    refused; one that stays inside is not (#1037)."""
    def built(name, *extra):
        entry = archive(m.base, name, "1.0.0")
        path = Path(entry["url"][len("file://"):])
        with tarfile.open(path, "w:gz") as t:
            exe = tarfile.TarInfo(f"{name}/bin/{name}")
            exe.mode, exe.size = 0o755, len(FAKE.encode())
            t.addfile(exe, io.BytesIO(FAKE.encode()))
            for member, kind, to in extra:
                info = tarfile.TarInfo(f"{name}/{member}")
                info.type, info.linkname = kind, to
                t.addfile(info)
        return dict(entry, sha256=hashlib.sha256(path.read_bytes()).hexdigest())

    link = tarfile.SYMTYPE
    bad = [built("absolute", ("l", link, "/etc")), built("up", ("l", link, "../../..")),
           built("chain", ("a", link, "c/../.."), ("c", link, ".")), built("dangling", ("l", link, "../../nothing")),
           built("loop", ("l", link, "l")), built("fifo", ("p", tarfile.FIFOTYPE, ""))]
    good = built("good", ("lib", link, "bin"), ("top", link, ".."), ("l", link, "lib/../bin/good"), ("none", link, "bin/none"))
    m.index(*bad, good)
    for e in bad:
        m.run("-backend-install", e["checker"], status=255, says=["cannot unpack"])
        check(not (m.home / "backends" / e["checker"]).exists(), f"{e['checker']} was installed")
    m.run("-backend-install", "good")
    check(m.leftovers() == [], m.leftovers())


def no_tools(m, deps):
    """Manyan makes, reads and removes an install itself: it runs no chmod or
    rm, and, built with its libraries (deps), no curl or tar either (#1013)."""
    standard(m)
    stubs, ran = m.base / "stubs", m.base / "tools.log"
    stubs.mkdir()
    for tool in ("chmod", "rm") + (("curl", "tar") if deps else ()):
        (stubs / tool).write_text(f"#!/bin/sh\necho {tool} >> '{ran}'\nexit 99\n")
        (stubs / tool).chmod(0o755)
    m.env["PATH"] = f"{stubs}{os.pathsep}{m.env['PATH']}"
    m.run("-backend-install", "tlc")
    m.run("-backend-remove", "tlc")
    check(not list((m.home / "backends").glob("tlc/*")), "tlc was not removed")
    check(m.leftovers() == [], m.leftovers())
    check(not ran.exists(), f"manyan ran: {ran.exists() and ran.read_text().split()}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("manyan")
    ap.add_argument("--net", action="store_true")
    ap.add_argument("--deps", action="store_true", help="MANYAN is built with CLI_DEPS=1")
    args = ap.parse_args()
    manyan = str(Path(args.manyan).resolve())
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp).resolve()
        for test in [install, odd_names, exits_zero, tlc_family, length_bound, run_dir_itf, jars, library, builtin, linked, entered, apalache, unmapped, signalled, refused_downloads, offline_and_remove, pin, pin_hash, pin_every_system, rebuilt_release, old_release, versions_file, list_all, registry, registry_skipped, other_systems, removal_stopped, races_and_removal, removed_between_checks, no_tar, unsafe_entries, pin_bare]:
            (tmp / test.__name__).mkdir()
            m = Manyan(manyan, tmp / test.__name__)
            test(m)
        (tmp / "no_tools").mkdir()
        no_tools(Manyan(manyan, tmp / "no_tools"), args.deps)
        if args.net:
            net(manyan, tmp / "net")
    print("backends.py: passed")


if __name__ == "__main__":
    main()
