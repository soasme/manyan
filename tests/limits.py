"""A check past -timeout or -memory ends itself: it says which, gives its
counts so far, exits 124 or 125, and leaves no process or file.

usage: limits.py MANYAN

STOPPED are checks that would run on: a search, with workers and without,
one long evaluation wherever the checker may be in one, a simulation. The
other cases: with -metadir a check keeps within a budget it does not without;
-recover goes on from the checkpoint of one stopped; a violation already being
reported is reported whole; with -coordinator the limit is the
coordinator's, whose workers end as it does; and an action nested past the
stack ends as TLC's StackOverflowError, or, where the stack holds it, at its
error, never in a crash.
"""
import json
import os
import re
import resource
import shlex
import signal
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

LONG = "\\A i, j \\in 1..100000 : i + j > %s"   # hours
MODULE = """---- MODULE L ----
EXTENDS Naturals, TLC
CONSTANT N
VARIABLES x, y
ASSUME %(assume)s
Init == x = 0 /\\ y = 0 /\\ %(init)s
Next == /\\ %(next)s
        /\\ \\/ x < N /\\ x' = x + 1 /\\ y' = y
           \\/ y < N /\\ y' = y + 1 /\\ x' = x
Inv == %(inv)s
====
"""
GROW, WORKERS = {}, ["-workers", "2"]
STOPPED = [   # a name, the module's parts, the options, the exit status
    ("search", GROW, ["-timeout", "0.5"], 124),
    ("search", GROW, ["-timeout", "0.5", *WORKERS], 124),
    ("search", GROW, ["-memory", "100M"], 125),
    ("search", GROW, ["-memory", "100M", *WORKERS], 125),
    ("search", GROW, ["-memory", "104857600", "-timeout", "60", "-tool"], 125),
    ("-metadir", GROW, ["-timeout", "0.5", "-metadir", "meta", *WORKERS], 124),
    ("simulation", GROW, ["-timeout", "0.5", "-simulate"], 124),
    ("-generate", GROW, ["-timeout", "0.5", "-generate"], 124),
    ("ASSUME", {"assume": LONG % 0}, ["-timeout", "0.3"], 124),
    ("Init", {"init": LONG % "x"}, ["-timeout", "0.3"], 124),
    ("Next", {"next": LONG % "x"}, ["-timeout", "0.3"], 124),
    ("an invariant", {"inv": LONG % "(x - x)"}, ["-timeout", "0.3"], 124),
    ("an invariant", {"inv": f"x + y < 400 \\/ {LONG % 0}"}, ["-timeout", "1", *WORKERS], 124),   # the workers in it
    ("a set", {"inv": "{<<i, j>> : i, j \\in 1..900} # {x} /\\ {{i} : i \\in 1..900000} # {}"}, ["-memory", "50M"], 125),
]
BAD = [("-timeout", v) for v in ("0", "-1", "x", "1s", "nan", "inf", "")] + \
      [("-memory", v) for v in ("0", "-1", "x", "1.5G", "1KB", "1T", "99999999999G", "")]


# without -memory, under a cgroup of 512 MB that kills (#1518)
CAPPED = [("search", GROW, []), ("search", GROW, WORKERS), ("search", GROW, ["-workers", "4"]), ("a set", STOPPED[-1][1], [])]
SCOPE = ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=512M", "-p", "MemorySwapMax=0"]


def write(tmp, parts, n=100000, more=""):
    (Path(tmp) / "L.tla").write_text(MODULE % {"assume": "TRUE", "init": "TRUE", "next": "TRUE", "inv": "TRUE", **parts})
    (Path(tmp) / "L.cfg").write_text(f"INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT N = {n}\n{more}")


def run(engine, tmp, options, timeout=60):
    """The process of a check in a session and a TMPDIR of its own, once it ended, and its output."""
    (Path(tmp) / "tmp").mkdir(exist_ok=True)
    p = subprocess.Popen(engine + ["-noTE", *options, "L"], cwd=tmp, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         start_new_session=True, env=dict(os.environ, TMPDIR=f"{tmp}/tmp"))
    try:
        return p, p.communicate(timeout=timeout)[0]
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, 9)
        return p, p.communicate()[0] + f"\nstill running after {timeout} s"


def left(p, tmp):
    """The processes and files a check left."""
    group = subprocess.run(["pgrep", "-g", str(p.pid)], capture_output=True, text=True).stdout.split()
    return group + [str(f) for d in ("tmp", "meta") for f in (Path(tmp) / d).rglob("*")]


def stopped(engine, tmp, parts, options, status):
    write(tmp, parts)
    (Path(tmp) / "meta").mkdir()
    began = time.monotonic()
    p, out = run(engine, tmp, ["-result", "r.json", *options])
    took = time.monotonic() - began
    said = {124: "The check ran out of time: -timeout gave it ", 125: "The check ran out of memory: -memory gave it "}[status]
    if p.returncode != status or said not in out or "No error" in out or left(p, tmp):
        return f"exit {p.returncode}, left {left(p, tmp)}: {out[-300:]!r}"
    if status == 124 and took > float(options[1]) + 5:   # a machine under load
        return f"{took:.1f} s"
    if "-tool" in options and f"@!@!@STARTMSG {status}:1 @!@!@" not in out:
        return out[-300:]
    r = json.loads((Path(tmp) / "r.json").read_text())
    counts = re.search(r"(\d+) states generated, (\d+) distinct states found, (\d+) states left on queue", out) or \
        re.search(r"The number of states generated: (\d+)", out)
    if not counts or [int(c) for c in counts.groups()] != [r[k] for k in ("generated", "distinct", "left")[:len(counts.groups())]] or \
            r["states"] or r["violated"] or (not parts and r["generated"] < 1000):
        return f"counts {counts and counts.groups()}, result {r}"
    return None


def spilled(engine, tmp):
    write(tmp, {}, 1300, "CHECK_DEADLOCK FALSE\n")   # 1.7 million states
    (Path(tmp) / "meta").mkdir()
    p, out = run(engine, tmp, ["-memory", "50M"])
    q, all = run(engine, tmp, ["-memory", "50M", "-metadir", "meta"])
    if (p.returncode, q.returncode) != (125, 0) or "1692601 distinct states found, 0 states left" not in all or left(q, tmp):
        return f"exit {p.returncode}, with -metadir {q.returncode}: {all[-300:]!r}"
    return None


def small_volume(engine, tmp):
    """A volume that refuses the sparse store's size, as macOS 10.15's under
    256 GiB do (#791): a limit on file size refuses it alike."""
    write(tmp, {}, 100, "CHECK_DEADLOCK FALSE\n")
    (Path(tmp) / "meta").mkdir()

    def limit():
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        resource.setrlimit(resource.RLIMIT_FSIZE, (1 << 37, resource.getrlimit(resource.RLIMIT_FSIZE)[1]))
    q = subprocess.run([*engine, "-metadir", "meta", "L"], cwd=tmp, preexec_fn=limit, capture_output=True, text=True, timeout=60)
    if q.returncode or "0 states left on queue" not in q.stdout or list((Path(tmp) / "meta").rglob("*")):
        return f"exit {q.returncode}: {(q.stdout + q.stderr)[-300:]!r}"
    return None


def recovered(engine, tmp):
    write(tmp, {}, 900, "CHECK_DEADLOCK FALSE\n")
    q, want = run(engine, tmp, [])
    for limits, options in (([["-timeout", t] for t in ("0.7", "0.2", "0.05")], ["-metadir", "meta"]), ([["-memory", "25M"]], WORKERS)):
        for limit in limits:   # a shorter time where a fast runner ends the check first
            p, out = run(engine, tmp, ["-checkpoint", "0.0001", *limit, *options])
            if p.returncode: break
        kept = re.search(r"-recover (\S+) goes on from the last checkpoint", out)
        if p.returncode not in (124, 125) or not kept:
            return f"{options}: exit {p.returncode}, no checkpoint kept: {out[-300:]!r}"
        q, got = run(engine, tmp, ["-recover", kept.group(1), *options])
        if q.returncode or want.splitlines()[-3:] != got.splitlines()[-3:] or "811801 distinct states found" not in got:
            return f"{options}: exit {q.returncode}: {got[-300:]!r}"
    return None


def deep(engine, tmp):
    write(tmp, {"next": "(\\A i \\in 1..100000 : TRUE) /\\ CHOOSE n \\in {} : TRUE"}, 1, "CHECK_DEADLOCK FALSE\n")
    p, out = run(engine, tmp, [])
    if (p.returncode, "Java StackOverflowError" in out or "no element of S satisfied P" in out) not in ((255, True), (75, True)):
        return f"exit {p.returncode}: {out[-300:]!r}"
    return None


def violated(engine, tmp):
    # Sleep in IOExec so the report crosses -timeout regardless of CPU load, while staying well inside the 10 s grace.
    (Path(tmp) / "IOUtils.tla").write_text(
        "---- MODULE IOUtils ----\n"
        "LOCAL INSTANCE Integers\n"
        "IOExec(command) == CHOOSE r \\in [exitValue : Int, stdout : STRING, stderr : STRING] : TRUE\n"
        "====\n")
    (Path(tmp) / "L.tla").write_text(
        "---- MODULE L ----\n"
        "EXTENDS Naturals, TLC, IOUtils\n"
        "VARIABLES x, y\n"
        "Init == x = 0 /\\ y = 0\n"
        "Next == x < 10 /\\ x' = x + 1 /\\ y' = y\n"
        "Inv == x < 5\n"
        'Alias == [x |-> x, slow |-> IOExec(<<"sh", "-c", "sleep 0.15">>).exitValue = 0 /\\ \\A i \\in 1..100 : i > 0]\n'
        "====\n")
    (Path(tmp) / "L.cfg").write_text("INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Alias\n")
    p, out = run(engine, tmp, ["-allow-io", "-timeout", "0.5"])
    if p.returncode != 12 or "Invariant Inv is violated" not in out or "State 6: " not in out or "ran out" in out:
        return f"exit {p.returncode}: {out[-300:]!r}"
    return None


def paused(engine, tmp):
    """TLCSet("pause") waiting for enter keeps to -timeout; each enter given resumes one."""
    write(tmp, {"next": '(x + y \\in {1, 2} => TLCSet("pause", TRUE))'}, 2, "CHECK_DEADLOCK FALSE\n")
    with subprocess.Popen(engine + ["-noTE", "-timeout", "1", "L"], cwd=tmp, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as p:
        try:
            p.wait(timeout=30)
        except subprocess.TimeoutExpired:
            p.kill()
            return "still waiting for enter after 30 s"
        out = p.stdout.read()
    if p.returncode != 124 or "Press enter" not in out:
        return f"exit {p.returncode}: {out[-300:]!r}"
    done = subprocess.run(engine + ["-noTE", "-timeout", "60", "L"], cwd=tmp, input="\n" * 100, capture_output=True, text=True, timeout=60)
    if done.returncode != 0 or done.stdout.count("Press enter") < 2:
        return f"with enters: exit {done.returncode}: {done.stdout[-300:]!r}"
    return None


def usage(engine, tmp):
    write(tmp, {}, 1)
    for option, v in BAD:
        p, out = run(engine, tmp, [option, v])
        if p.returncode != 255 or f"manyan: {option} takes a positive number of " not in out:
            return f"{option} {v!r}: exit {p.returncode}: {out[-300:]!r}"
    return None


def coordinator(engine, tmp):
    write(tmp, {})
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = str(s.getsockname()[1])
    worker = subprocess.Popen(engine + ["-join", f"127.0.0.1:{port}"], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    os.environ["MANYAN_DIST_LEVEL"] = "1"
    try:
        p, out = run(engine, tmp, ["-coordinator", port, "-timeout", "3"])
        _, said = worker.communicate(timeout=20)
    except subprocess.TimeoutExpired:
        worker.kill()
        return "the worker still running"
    finally:
        del os.environ["MANYAN_DIST_LEVEL"]
    served = re.search(r"this worker expanded (\d+) states", said)
    if p.returncode != 124 or not served or int(served.group(1)) == 0:
        return f"exit {p.returncode}, the worker's {worker.returncode}: {said!r} {out[-300:]!r}"
    return None


CHAIN = """---- MODULE L ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == %s /\\ x' = x + 1
Spec == Init /\\ [][Next]_x
P == [](x >= 0 => [](%s))
View == x
====
"""


def early_check(engine, tmp):
    """The check during the search, from 1024 states (#1487): it must not
    judge TLCGet's "queue" on states not yet expanded, and still finds a
    violation of a property of the states alone on an endless chain."""
    os.environ["MANYAN_LIVE_LEVEL"] = "1024"
    try:
        for what, next_, holds, status in (
                ("the queue's", "x < 3000", 'TLCGet("queue") = 1 \\/ x >= 3000', 0),
                ("the states'", "x >= 0", "x < 500", 12)):
            (Path(tmp) / "L.tla").write_text(CHAIN % (next_, holds))
            (Path(tmp) / "L.cfg").write_text("SPECIFICATION Spec\nPROPERTY P\nVIEW View\nCHECK_DEADLOCK FALSE\n")
            p, out = run(engine, tmp, [])
            if p.returncode != status:
                return f"{what} property: exit {p.returncode}: {out[-300:]!r}"
    finally:
        del os.environ["MANYAN_LIVE_LEVEL"]
    return None


def file_limit_counted(engine, tmp):
    """Under `ulimit -f`, -memory with workers, which counts shared memory in
    a file, goes on without counting it; SIGXFSZ had ended the check (#1681)."""
    write(tmp, {}, 100, "CHECK_DEADLOCK FALSE\n")
    p, out = run(["sh", "-c", 'ulimit -f 1000; exec "$@"', "sh", *engine], tmp, ["-memory", "1000M", *WORKERS])
    if p.returncode != 0 or "No error has been found" not in out:
        return f"exit {p.returncode}:\n{out[-800:]}"


def serialize_cut_short(engine, tmp):
    """A Serialize that `ulimit -f` cuts short says so (#1686)."""
    if os.name == "nt":
        return None
    t = Path(tmp)
    (t / "IOUtils.tla").write_text("---- MODULE IOUtils ----\nSerialize(payload, dest, options) == TRUE\n====\n")
    (t / "L.tla").write_text('---- MODULE L ----\nEXTENDS IOUtils, TLC, Naturals, Sequences\n'
                             'D[n \\in 0..21] == IF n = 0 THEN "a" ELSE LET h == D[n-1] IN h \\o h\n'
                             'ASSUME PrintT(Serialize(D[21], "o.txt", [format |-> "TXT", charset |-> "UTF-8", '
                             'openOptions |-> <<"WRITE", "CREATE">>]).stderr)\n====\n')
    (t / "L.cfg").write_text("")
    p, out = run(["sh", "-c", 'ulimit -f 1000; exec "$@"', "sh", *engine], tmp, ["-allow-io"])
    if "java.io.IOException: File too large" not in out:
        return f"exit {p.returncode}: {out[-300:]!r}"
    return None


def gzip_stopped(engine, tmp):
    """A gzip that stops before the value is written fails IOSerialize, which
    the check reports; SIGPIPE had ended it with no report (#1665)."""
    if os.name == "nt":
        return None
    t = Path(tmp)
    (t / "gzip").write_text("#!/bin/sh\nexit 1\n")
    (t / "gzip").chmod(0o755)
    (t / "IOUtils.tla").write_text("---- MODULE IOUtils ----\nIOSerialize(val, absoluteFilename, compress) == TRUE\n====\n")
    (t / "G.tla").write_text('---- MODULE G ----\nEXTENDS IOUtils, Integers\nASSUME IOSerialize([i \\in 1..100000 |-> i], "o.gz", TRUE)\n====\n')
    (t / "G.cfg").write_text("")
    env = dict(os.environ, PATH=f"{t}:{os.environ['PATH']}")
    p = subprocess.run(engine + ["-allow-io", "G"], cwd=tmp, env=env, capture_output=True, text=True, timeout=60)
    if p.returncode <= 0 or "\no.gz (" not in p.stdout:
        return f"exit {p.returncode}: {p.stdout[-300:]!r}"
    return None


def capped(engine, tmp, parts, options):
    write(tmp, parts, n=100000000)
    p, out = run(SCOPE + engine, tmp, options, timeout=600)   # fills 400 MB, on a busy runner slowly
    if p.returncode != 125 or "without -memory it takes 400 MB of the 512 MB its cgroup allows" not in out:
        return f"exit {p.returncode}:\n{out[-800:]}"
    if "distinct states found" not in out:
        return f"no counts:\n{out[-800:]}"


def cgroups():
    """Whether this system can run a command under a memory limit of its own."""
    try:
        return sys.platform.startswith("linux") and subprocess.run(SCOPE + ["true"], capture_output=True).returncode == 0
    except OSError:
        return False


def file_limit(engine, tmp):
    """Under `ulimit -f`, a check without -memory takes none: it would count shared memory in a file (#1518)."""
    write(tmp, {}, 100, "CHECK_DEADLOCK FALSE\n")
    p, out = run(["sh", "-c", 'ulimit -f 100000; exec "$@"', "sh", *engine], tmp, WORKERS)
    if p.returncode != 0 or "No error has been found" not in out:
        return f"exit {p.returncode}:\n{out[-800:]}"


def main():
    engine = shlex.split(sys.argv[1])
    engine[0] = str(Path(engine[0]).resolve())
    cases = [(f"{name} {' '.join(options)}", lambda e, t, a=(parts, options, status): stopped(e, t, *a))
             for name, parts, options, status in STOPPED]
    cases += [(f.__name__, f) for f in (spilled, small_volume, recovered, deep, violated, paused, usage, coordinator, early_check, file_limit, file_limit_counted, serialize_cut_short, gzip_stopped)]
    if cgroups():
        cases += [(f"capped {name} {' '.join(options)}", lambda e, t, a=(parts, options): capped(e, t, *a)) for name, parts, options in CAPPED]
    else:
        print("limits.py: the default -memory cases skipped, no systemd-run --user scope here")
    passed = 0
    for name, case in cases:
        with tempfile.TemporaryDirectory() as tmp:
            why = case(engine, tmp)
        if why:
            print(f"FAIL {name} - {why}")
        passed += not why
    print(f"limits {passed:>22}/{len(cases)}")
    sys.exit(passed != len(cases))


main()
