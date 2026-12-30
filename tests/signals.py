"""SIGTERM and SIGINT end Manyan with no scratch directory left behind (#343):
the fetched repositories of tlasm, a backend's install and run, and -join's
files; SIGPIPE, a check's run directory (#1471). With -result, SIGINT, SIGTERM
and SIGHUP leave the file whole (#1922). Each case starts a command that blocks, waits for its scratch directory,
signals Manyan alone (as timeout(1) does), and expects TMPDIR to be empty.

usage: signals.py MANYAN
"""
import hashlib
import io
import json
import os
import platform
import shutil
import signal
import socket
import subprocess
import sys
import tarfile
import tempfile
import time
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

TARGET = {"Darwin": "macos", "Linux": "linux"}[platform.system()] + "-" + {"arm64": "arm64", "aarch64": "arm64", "x86_64": "x86_64", "AMD64": "x86_64"}[platform.machine()]
manyan = os.path.abspath(sys.argv[1])
failed = []


def wait_for(cond, secs=30):
    end = time.time() + secs
    while time.time() < end:
        if cond():
            return True
        time.sleep(0.05)
    return False


def left(tmp):
    return sorted(str(p.relative_to(tmp)) for p in tmp.rglob("*"))


def signalled(name, sig, args, env, cwd, tmp, ready):
    """manyan args, signalled once ready() says its scratch directory is there."""
    p = subprocess.Popen([manyan, *args], env=env, cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                         stderr=subprocess.DEVNULL, start_new_session=True)
    try:
        if not wait_for(ready):
            failed.append(f"{name}: no scratch directory was made")
            return
        os.kill(p.pid, sig)
        try:
            p.wait(timeout=30)
        except subprocess.TimeoutExpired:
            failed.append(f"{name}: still running after {sig.name}")
            return
        if p.returncode != -sig:
            failed.append(f"{name}: exit {p.returncode}, not death by {sig.name}")
        if left(tmp):
            failed.append(f"{name}: left {[x for x in left(tmp) if "/" not in x]}")
    finally:
        try:
            os.killpg(p.pid, signal.SIGKILL)   # what Manyan started: git, the checker
        except ProcessLookupError:
            pass
        p.wait()


def tlasm(base, sig):
    tmp = base / f"tlasm-{sig.name}"
    (tmp / "proj").mkdir(parents=True)
    (tmp / "proj/tlasm.json").write_text('{"tlasm": 1, "name": "p"}\n')
    env = dict(os.environ, TMPDIR=str(tmp / "t"), GIT_SSH_COMMAND="sleep 60 #", GIT_TERMINAL_PROMPT="0")
    (tmp / "t").mkdir()   # git hangs on a peer that is never reached
    signalled(f"tlasm {sig.name}", sig, ["-add", "ssh://127.0.0.1/x"], env, tmp / "proj", tmp / "t", lambda: any((tmp / "t").glob("tlasm-*/0")))


def writing(base, sig):
    """A signal while git still writes in the scratch directory stops git and
    then removes it (#1940)."""
    tmp = base / f"writing-{sig.name}"
    for d in "proj", "t", "bin":
        (tmp / d).mkdir(parents=True)
    (tmp / "proj/tlasm.json").write_text('{"tlasm": 1, "name": "p"}\n')
    (tmp / "bin/git").write_text('#!/bin/sh\nfor a; do case $a in *tlasm-??????/*) d=${a#*=};; esac; done\n'
                                 '[ "$d" ] || exit 1\nwhile :; do mkdir -p "$d/a"; : > "$d/a/f"; done\n')
    (tmp / "bin/git").chmod(0o755)
    env = dict(os.environ, TMPDIR=str(tmp / "t"), PATH=f"{tmp / 'bin'}:{os.environ['PATH']}")
    signalled(f"tlasm writing {sig.name}", sig, ["-add", "ssh://127.0.0.1/x"], env, tmp / "proj", tmp / "t",
              lambda: any((tmp / "t").glob("tlasm-*/*/a/f")))


def archive(base, script):
    path = base / f"tlc-1.0.0-{TARGET}.tar.gz"
    with tarfile.open(path, "w:gz") as t:
        for member, data, mode in (("tlc/bin/tlc", script.encode(), 0o755),
                                   ("tlc/checker.json", json.dumps({"checker": "tlc", "version": "1.0.0", "run": ["-metadir", "{tmp}", "{module}"]}).encode(), 0o644)):
            info = tarfile.TarInfo(member)
            info.size, info.mode = len(data), mode
            t.addfile(info, io.BytesIO(data))
    return {"checker": "tlc", "version": "1.0.0", "target": TARGET, "url": f"file://{path}", "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}


def backend_env(base):
    (base / "tmp").mkdir(parents=True)
    return dict(os.environ, MANYAN_HOME=str(base / "home"), TMPDIR=str(base / "tmp"),
                MANYAN_BACKENDS_INDEX=f"file://{base}/index.json", MANYAN_BACKENDS_RELEASES=f"file://{base}/releases")


def scratch(base):
    return any(base.glob("tmp/.tmp-*"))


def backend_install(base):
    base = base / "install"
    env = backend_env(base)
    fifo = base / "slow.tar.gz"
    os.mkfifo(fifo)   # nobody writes it: the download blocks, as a slow server does
    (base / "index.json").write_text(json.dumps({"release": "20261223", "artifacts": [dict(archive(base, ""), url=f"file://{fifo}")]}))
    # both scratch directories, the temporary one and the one in the home
    signalled("backend-install SIGTERM", signal.SIGTERM, ["-backend-install", "tlc"], env, base, base / "tmp",
              lambda: scratch(base) and any(base.glob("home/backends/.tmp-*")))
    shutil.rmtree(base / "home" / "backends", ignore_errors=True)


def backend_run(base):
    base = base / "run"
    env = backend_env(base)
    (base / "index.json").write_text(json.dumps({"release": "20261223", "artifacts": [archive(base, "#!/bin/sh\nexec sleep 60\n")]}))
    (base / "Spec.tla").write_text("")
    subprocess.run([manyan, "-backend-install", "tlc"], env=env, cwd=base, capture_output=True, check=True)
    signalled("backend run SIGTERM", signal.SIGTERM, ["-backend", "tlc", "Spec"], env, base, base / "tmp", lambda: scratch(base))


def big(base):
    """A model of 64 million states, more than a case waits for."""
    (base / "Big.tla").write_text(
        "---- MODULE Big ----\nEXTENDS Naturals\nVARIABLES a, b, c\nInit == a = 0 /\\ b = 0 /\\ c = 0\n"
        "Next == \\/ a < 400 /\\ a' = a + 1 /\\ UNCHANGED <<b, c>>\n"
        "        \\/ b < 400 /\\ b' = b + 1 /\\ UNCHANGED <<a, c>>\n"
        "        \\/ c < 400 /\\ c' = c + 1 /\\ UNCHANGED <<a, b>>\n"
        "Spec == Init /\\ [][Next]_<<a, b, c>>\n====\n")
    (base / "Big.cfg").write_text("SPECIFICATION Spec\n")


def check(base, workers):
    base = base / f"check{workers}"
    (base / "tmp").mkdir(parents=True)
    big(base)
    signalled(f"check -workers {workers} SIGPIPE", signal.SIGPIPE, ["-workers", str(workers), "-metadir", "tmp", "-config", "Big.cfg", "Big"],
              dict(os.environ), base, base / "tmp", lambda: any((base / "tmp").iterdir()))


def result(base, sig, workers, group):
    """A signalled check writes -result, prints nothing more and ends by the signal."""
    name = f"-result -workers {workers} {sig.name}" + (" to the group" if group else "")
    base = base / f"result{sig.name}{workers}{group}"
    base.mkdir()
    big(base)
    (base / "r.json").write_text("stale")
    with open(base / "out", "wb") as out:
        p = subprocess.Popen([manyan, "-result", "r.json", "-workers", str(workers), "-config", "Big.cfg", "Big"], cwd=base,
                             stdin=subprocess.DEVNULL, stdout=out, stderr=out, start_new_session=True)
    try:
        if not wait_for(lambda: not (base / "r.json").exists()):
            failed.append(f"{name}: an earlier run's file was not removed")
            return
        time.sleep(2)
        (os.killpg if group else os.kill)(p.pid, sig)
        try:
            p.wait(timeout=30)
        except subprocess.TimeoutExpired:
            failed.append(f"{name}: still running")
            return
        if p.returncode != -sig:
            failed.append(f"{name}: exit {p.returncode}, not death by {sig.name}")
        try:
            r = json.loads((base / "r.json").read_text())
        except (OSError, ValueError) as e:
            failed.append(f"{name}: no result: {e}")
            return
        said = (base / "out").read_text()
        if not r["distinct"] or "states generated," in said or "Error" in said or "stopped" in said:
            failed.append(f"{name}: distinct {r['distinct']}, output:\n{said[-500:]}")
        if sorted(x.name for x in base.glob("r.json*")) != ["r.json"]:
            failed.append(f"{name}: left {list(base.glob('r.json*'))}")
    finally:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        p.wait()


def building(base, options):
    """A signal while -jit's cc still runs stops it and removes its directory."""
    name = f"-jit {' '.join(options)} SIGTERM".replace("  ", " ")
    base = base / f"jit{len(options)}"
    (base / "tmp").mkdir(parents=True)
    big(base)
    (base / "cc").write_text(f"#!/bin/sh\necho $$ > '{base}/pid'\nexec sleep 60\n")
    (base / "cc").chmod(0o755)
    env = dict(os.environ, TMPDIR=str(base / "tmp"), MANYAN_JIT_CC=str(base / "cc"), MANYAN_JIT_AFTER="0")
    signalled(name, signal.SIGTERM, ["-jit", *options, "-config", "Big.cfg", "Big"], env, base, base / "tmp",
              lambda: (base / "pid").exists() and any((base / "tmp").iterdir()))
    try:
        os.kill(int((base / "pid").read_text()), signal.SIGKILL)
        failed.append(f"{name}: cc was left running")
    except (OSError, ValueError):
        pass


def refused(base):
    """A command refused after -result leaves no file, not an empty one."""
    (base / "r.json").write_text("stale")
    subprocess.run([manyan, "-result", "r.json", "-nosuchflag", "M"], cwd=base, capture_output=True)
    if list(base.glob("r.json*")):
        failed.append(f"-result then a refused option: left {list(base.glob('r.json*'))}")


def join(base):
    base = base / "join"
    (base / "tmp").mkdir(parents=True)
    big(base)
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = s.getsockname()[1]
    env = dict(os.environ, TMPDIR=str(base / "tmp"))
    coordinator = subprocess.Popen([manyan, "-coordinator", str(port), "-workers", "1", "-config", "Big.cfg", "Big"], env=env, cwd=base,
                                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
    try:
        time.sleep(1)
        signalled("join SIGTERM", signal.SIGTERM, ["-join", f"127.0.0.1:{port}", "-workers", "1"], env, base, base / "tmp",
                  lambda: any((base / "tmp").glob("manyan-join-*")))
    finally:
        os.killpg(coordinator.pid, signal.SIGKILL)
        coordinator.wait()


with tempfile.TemporaryDirectory() as d:
    base = Path(d).resolve()
    tlasm(base, signal.SIGTERM)
    tlasm(base, signal.SIGINT)
    writing(base, signal.SIGTERM)
    writing(base, signal.SIGINT)
    backend_install(base)
    backend_run(base)
    join(base)
    check(base, 1)
    check(base, 4)
    refused(base)
    building(base, [])
    building(base, ["-result", "r.json"])
    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        result(base, sig, 1, False)
        result(base, sig, 4, True)   # as a terminal's Ctrl-C does
if failed:
    sys.exit("signals.py: FAILED:\n" + "\n".join(failed))
print("signals.py: passed")
