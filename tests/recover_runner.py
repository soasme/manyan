"""A check killed after a checkpoint goes on from it to what a check not
stopped prints, but the initial states, which it does not compute again.

usage: recover_runner.py MANYAN

With RECOVER_SHARD=I/N it runs every Nth case from the Ith (from 0), for
jobs that split the cases between them. Each case prints a line with its
time as it ends, so a run that dies names the last one.

Each case checks MODEL with checkpoints (-checkpoint), is killed after
one, and goes on from it (-recover), with the options of each
side: other workers, a compressed checkpoint (-gzip), the states in files
(-metadir), temporal properties that hold and fail, workers that join
(-coordinator, two joining for each run), what it counted (-coverage),
-strict's integers past 64 bits, and the counts that workers that joined
read in a level it was killed in. The model's strings are made as it is checked, so the
checkpoint keeps their order; its levels are wide enough for workers.
A checkpoint whose counts are damaged is refused, as -simulate's -recover
is; one of -metadir leaves out the states let go, and a check whose
-metadir disk fills ends with a message and leaves no files.
"""
import contextlib
import os
import re
import shlex
import signal
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

MODEL = """---- MODULE R ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x, y, w, z
Init == x = 0 /\\ y = 0 /\\ w = 0 /\\ z = {}
Next == /\\ x < 60 /\\ y < 60 /\\ w < 60
        /\\ \\/ x' = x + 1 /\\ UNCHANGED <<y, w>>
           \\/ y' = y + 1 /\\ UNCHANGED <<x, w>>
           \\/ w' = w + 1 /\\ UNCHANGED <<x, y>>
        /\\ z' = IF (x + w) % 40 = 0 THEN z \\cup {ToString(y % 5) \\o "s"} ELSE z
Inv == x + y + w < 150
vars == <<x, y, w, z>>
Spec == Init /\\ [][Next]_vars
Holds == <>[](x + y + w >= 0)
Fails == <>(x + y + w = 1000)
\\* a property with a tableau, whose graph -coverage counts by (#1476)
Leads == (x = 3) ~> (y = 7)
\\* a level of 3000 states whose growth leaps from 1 to 100: workers give
\\* states back, and the search's new ones are among the workers' by index
GInit == x \\in 1..3000 /\\ y = 0 /\\ w = 0 /\\ z = {}
GNext == \\/ w = 0 /\\ w' = 1 /\\ UNCHANGED <<x, y, z>>
         \\/ w = 1 /\\ w' = 2 /\\ y' \\in 1..100 /\\ UNCHANGED <<x, z>>
         \\/ w = 2 /\\ y < 103 /\\ y' = y + 3 /\\ UNCHANGED <<x, w, z>>
\\* what the checkpoint keeps beside the states: TLCSet's registers, and
\\* whether a _POSSIBLE predicate was witnessed, here only before it
CInit == Init /\\ TLCSet(1, 0) /\\ TLCSet(2, <<Nat, SUBSET (1..40), Seq({1})>>)
CNext == Next /\\ TLCSet(1, TLCGet(1) + 1) /\\ x \\in TLCGet(2)[1] /\\ {1} \\in TLCGet(2)[2]
Early == x + y + w < 2
Post == PrintT(<<"expansions", TLCGet(1)>>)
\\* -strict's integers past 64 bits, in the states and their fingerprints
BInit == x \\in {2^70, 0 - 2^90} /\\ y = 0 /\\ w = 0 /\\ z = {}
BNext == /\\ y < 200 /\\ w < 200
         /\\ \\/ y' = y + 1 /\\ UNCHANGED <<x, w, z>>
            \\/ w' = w + 1 /\\ x' = x * 3 /\\ UNCHANGED <<y, z>>
\\* workers that joined read the counts as the level began, also after a
\\* checkpoint within it: else the next level has more states
DNext == w < 40 /\\ w' = w + 1 /\\ x' = x % 1000 /\\ y' = TLCGet("distinct") /\\ UNCHANGED z
\\* a violation the checks of liveness during the search, from 1024 states
\\* (MANYAN_LIVE_LEVEL), find at the one made where one not stopped makes it (#1473)
PInit == x \\in 0..999 /\\ y = 0 /\\ w = 0 /\\ z = {}
PNext == y < 50 /\\ ~(x = 0 /\\ y = 26) /\\ y' = y + 1 /\\ UNCHANGED <<x, w, z>>
PSpec == PInit /\\ [][PNext]_vars /\\ WF_vars(PNext)
Reaches == <>(y = 50)
\\* a violation the first check holds, reported at 8192 states: recovered between
\\* the two, too (#1989)
HInit == x \\in 1..300 /\\ y = 0 /\\ w = 0 /\\ z = {}
HNext == y < 100 /\\ ~(x = 1 /\\ y = 1) /\\ y' = y + 1 /\\ UNCHANGED <<x, w, z>>
HSpec == HInit /\\ [][HNext]_vars /\\ WF_vars(HNext)
HReaches == <>(y = 100)
====
"""
CONFIGS = {"invariant": "INIT Init\nNEXT Next\nINVARIANT Inv\n", "deadlock": "INIT Init\nNEXT Next\n",
           "holds": "SPECIFICATION Spec\nPROPERTY Holds\n", "fails": "SPECIFICATION Spec\nPROPERTY Fails\n",
           "leads": "SPECIFICATION Spec\nPROPERTY Leads\n", "given": "INIT GInit\nNEXT GNext\n", "big": "INIT BInit\nNEXT BNext\n", "distinct": "INIT GInit\nNEXT DNext\n",
           "prefix": "SPECIFICATION PSpec\nPROPERTY Reaches\n",
           "held": "SPECIFICATION HSpec\nPROPERTY HReaches\n",
           "counted": "INIT CInit\nNEXT CNext\n_POSSIBLE Early\nPOSTCONDITION Post\n"}
EVERY = ["-checkpoint", "0.000001"]   # each 256 states and level
os.environ["MANYAN_COMP_WAIT"] = "1"   # -jit's layouts, were they inferred, from the first states
COORD = ["-coordinator", "PORT"]
CASES = [  # the config, the options checkpointing, the checkpoint killed after, the options recovering
    ("invariant", EVERY, 40, []),
    ("invariant", EVERY + ["-continue"], 40, ["-continue"]),   # its violations are all past the checkpoint
    ("invariant", EVERY + ["-continue", "-workers", "4"], 40, ["-continue", "-workers", "3"]),
    ("invariant", EVERY + ["-workers", "4"], 40, ["-workers", "3"]),
    ("invariant", EVERY, 40, ["-workers", "2"]),
    ("invariant", EVERY + ["-gzip"], 40, []),
    ("invariant", EVERY + ["-jit"], 40, ["-jit"]),   # no layout inferred: none the recovery would not know
    ("invariant", EVERY, 40, ["-jit"]),
    ("deadlock", EVERY + ["-metadir", "meta"], 40, ["-metadir", "meta", "-workers", "4"]),
    ("given", EVERY + ["-workers", "4"], 2, ["-metadir", "meta"]),   # one process recovers the workers' store
    ("invariant", EVERY, None, []),   # not killed: a checkpoint it cannot write ends it
    ("invariant", EVERY + ["-gzip"], "gzip", []),   # or one gzip stops compressing
    ("counted", EVERY, 40, []),
    ("prefix", EVERY, 60, []),   # past the checks of liveness at 2000 and 8000 states
    ("held", EVERY, 7, []),   # past the check at 1024 states, before the one at 8192
    ("big", EVERY + ["-strict", "-metadir", "meta", "-workers", "2"], 10, ["-strict", "-metadir", "meta"]),
    ("deadlock", EVERY + ["-coverage", "999"], 40, ["-coverage", "999"]),   # no report before the end, however slow
    ("leads", EVERY + ["-coverage", "999"], 40, ["-coverage", "999"]),
    ("counted", EVERY + ["-coverage", "999"], 40, ["-coverage", "999"]),   # _POSSIBLE names a module by the time
    ("holds", ["-checkpoint", "0.002"], 3, []),   # past the checks of liveness at 2^16 states and 2^17
    ("fails", ["-checkpoint", "0.002", "-workers", "4"], 1, []),   # liveness checked during the search (#554) fails it before a second
    ("invariant", EVERY + COORD, 40, COORD),
    ("deadlock", EVERY + ["-metadir", "meta"] + COORD, 40, ["-metadir", "meta"] + COORD),
    ("distinct", EVERY + ["-workers", "2"] + COORD, 1, ["-workers", "2"] + COORD),
]


@contextlib.contextmanager
def joined(command):
    """command, and if it names -coordinator, a free port for it and two
    workers that join, until done."""
    if "-coordinator" not in command:
        yield command
        return
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = str(s.getsockname()[1])
    command = [port if c == "PORT" else c for c in command]
    worker = subprocess.Popen([command[0], "-join", f"127.0.0.1:{port}", "-workers", "2"], start_new_session=True,
                              stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        yield command
    finally:
        try:
            os.killpg(worker.pid, signal.SIGKILL)
        except OSError:   # they have left
            pass
        worker.wait()


def killed(command, directory, last):
    """The run directory of its checkpoint `last`, after which it was killed."""
    run, n = None, 0
    with joined(command) as command, subprocess.Popen(command, cwd=directory, stdout=subprocess.PIPE, text=True) as p:
        for line in p.stdout:
            if line.startswith("Checkpointing of run "):
                run = line.removeprefix("Checkpointing of run ").strip()
            n += line.startswith("Checkpointing completed")
            if n == last:
                p.send_signal(signal.SIGKILL)
                break
    return run if n == last else None


def unwritten(command, directory):
    """The run directory a check leaves as it fails to write a checkpoint,
    files limited in size, as a full disk would: the last one it wrote."""
    def limit():
        import resource
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)   # a write past the limit fails instead
        resource.setrlimit(resource.RLIMIT_FSIZE, (200000, 200000))
    p = subprocess.run(command, cwd=directory, capture_output=True, text=True, preexec_fn=limit)
    kept = re.search(r"-recover (\S+) goes on from the last checkpoint", p.stderr)
    return kept.group(1) if p.returncode == 255 and kept else None


def gzip_stopped(command, directory):
    """The run directory a check leaves as gzip stops reading the 30th
    checkpoint: the last one written."""
    bin = Path(directory) / "bin"
    bin.mkdir()
    (bin / "gzip").write_text(f"""#!/bin/sh
n=$(cat {bin}/count 2>/dev/null || echo 0); echo $((n + 1)) > {bin}/count
if [ "$1" = -c ] && [ "$n" -ge 30 ]; then head -c 100 > /dev/null; exit 1; fi
PATH={shlex.quote(os.environ["PATH"])} exec gzip "$@"
""")
    (bin / "gzip").chmod(0o755)
    env = dict(os.environ, PATH=f"{bin}:{os.environ['PATH']}")
    p = subprocess.run(command, cwd=directory, capture_output=True, text=True, env=env)
    kept = re.search(r"-recover (\S+) goes on from the last checkpoint", p.stderr)
    return kept.group(1) if p.returncode == 255 and "cannot write" in p.stderr and kept else None


def damaged(engine, tmp):
    """Each count of the header (nstates, expanded, nlevels) made -1 is
    refused as damaged, not read past what was allocated; so is a
    checkpoint with one bit flipped, in the header's generated count or
    the middle of its states."""
    run = killed(engine + EVERY + ["R"], tmp, 40)
    path = Path(tmp) / run / "checkpoint"
    good, refused = path.read_bytes(), 0
    damages = [good[:offset] + (-1).to_bytes(4, sys.byteorder, signed=True) + good[offset + 4:] for offset in (36, 40, 44)]
    for offset in (66, len(good) // 2):
        damages.append(good[:offset] + bytes([good[offset] ^ 1]) + good[offset + 1:])
    for damage in damages:
        path.write_bytes(damage)
        p = subprocess.run(engine + ["-recover", run, "R"], cwd=tmp, capture_output=True, text=True)
        refused += p.returncode == 255 and "it is damaged" in p.stderr
    return refused == len(damages)


def let_go(engine, tmp):
    """With -metadir, the checkpoint leaves out the states expanded and let
    go, most of the store: it is smaller by half the store than one
    without, and goes on to what a check not stopped prints."""
    vs = [f"v{k}" for k in range(96)]   # states of 400 bytes
    (Path(tmp) / "P.tla").write_text(f"---- MODULE P ----\nEXTENDS Naturals\nVARIABLE d, x, {', '.join(vs)}\n"
        f"Init == d = 0 /\\ x \\in 1..1024 /\\ " + " /\\ ".join(f"{v} = x + {k}00000" for k, v in enumerate(vs)) + "\n"
        f"Next == d < 40 /\\ d' = d + 1 /\\ UNCHANGED x /\\ " + " /\\ ".join(f"{v}' = {v} + 1" for v in vs) + "\n====\n")
    (Path(tmp) / "P.cfg").write_text("INIT Init\nNEXT Next\n")
    sizes = []
    for meta in ([], ["-metadir", "meta"]):
        run = killed(engine + ["-deadlock"] + EVERY + meta + ["P"], tmp, 40)
        path = Path(tmp) / run / "checkpoint"
        sizes.append(path.stat().st_size)
    store = int.from_bytes(path.read_bytes()[88:96], sys.byteorder)   # the header's store_n
    want = subprocess.run(engine + ["-deadlock", "P"], cwd=tmp, capture_output=True, text=True).stdout.splitlines()[-2:]
    got = subprocess.run(engine + ["-deadlock", "-metadir", "meta", "-recover", run, "P"], cwd=tmp, capture_output=True, text=True).stdout.splitlines()[-2:]
    return sizes[0] - sizes[1] > store // 2 and got == want


def left_behind(engine, tmp):
    """With -metadir and many workers, the checkpoint has also what a worker
    wrote after the states around its chunk of the store were let go (#1441):
    each of 24 goes on to what a check not stopped prints. Which worker is
    left behind is by chance; before the fix some of the 24 failed."""
    vs = "x y z u".split()
    (Path(tmp) / "Q.tla").write_text("---- MODULE Q ----\nEXTENDS Naturals\nVARIABLES x, y, z, u\n"
        "Init == x = 0 /\\ y \\in 0..1 /\\ z = 0 /\\ u = 0\n"
        + "".join(f"A{v} == {v}' = ({v} + 1) % 23 /\\ UNCHANGED <<{', '.join(w for w in vs if w != v)}>>\n" for v in vs)
        + "B == x <= (u + 1) % 23 /\\ x' = (y + 3) % 23 /\\ UNCHANGED <<y, z, u>>\n"
        "Next == Ax \\/ Ay \\/ Az \\/ Au \\/ B\n====\n")
    (Path(tmp) / "Q.cfg").write_text("INIT Init\nNEXT Next\n")
    options = engine + ["-deadlock", "-workers", "16", "-metadir", "meta"]
    want = subprocess.run(options + ["Q"], cwd=tmp, capture_output=True, text=True).stdout.splitlines()[-2:]
    for k in range(10, 58, 2):
        run = killed(options + EVERY + ["Q"], tmp, k)
        if not run or not (Path(tmp) / run / "checkpoint").exists():   # it ended before the kill
            continue
        got = subprocess.run(options + ["-recover", run, "Q"], cwd=tmp, capture_output=True, text=True).stdout.splitlines()[-2:]
        if got != want:
            return False
    return True


def simulated(engine, tmp):
    """-simulate has no checkpoint to go on from: -recover is refused."""
    run = killed(engine + EVERY + ["R"], tmp, 40)
    try:   # one that takes it simulates without end
        p = subprocess.run(engine + ["-simulate", "-depth", "5", "-recover", run, "R"], cwd=tmp, capture_output=True, text=True, timeout=30)
    except subprocess.TimeoutExpired:
        return False
    return p.returncode == 255 and "-simulate takes no -recover" in p.stderr


def disk_full(engine, tmp):
    """-metadir on a disk too small for the search (Linux's /run/lock, of a
    few MB): a message and the error's status, its files gone. None where
    there is no such disk."""
    small = Path("/run/lock")
    if not (small.is_dir() and os.access(small, os.W_OK)) or os.statvfs(small).f_blocks * os.statvfs(small).f_frsize > 64 << 20:
        return None
    meta = Path(tempfile.mkdtemp(dir=small))
    try:
        p = subprocess.run(engine + ["-deadlock", "-metadir", str(meta), "R"], cwd=tmp, capture_output=True, text=True, timeout=300)
        return p.returncode == 255 and "no room on the disk" in p.stderr and not any(meta.rglob("*"))
    finally:
        subprocess.run(["rm", "-rf", str(meta)])


def picked(engine, tmp):
    """The states marked explored at PickSuccessor's prompt are in the
    checkpoint: the recovered check counts them as one not stopped does (#1477).
    Each state takes a while to expand, so that the check is still running
    when it is killed, also where a checkpoint is slow to print (Windows)."""
    (Path(tmp) / "P.tla").write_text("---- MODULE P ----\nEXTENDS Naturals, TLCExt\nVARIABLES x, y\n"
        "Init == x = 0 /\\ y = 0\n"
        "Next == /\\ \\/ x < 3000 /\\ (\\A i \\in 1..5000 : i > 0) /\\ x' = x + 1 /\\ y' = y\n"
        "           \\/ x = 0 /\\ y = 0 /\\ x' = x /\\ y' = 1\n"
        "        /\\ PickSuccessor(y' = y)\n====\n")
    (Path(tmp) / "P.cfg").write_text("INIT Init\nNEXT Next\n")
    for workers in ("1", "4"):
        options = engine + ["-deadlock", "-workers", workers]
        counts = lambda out: [l for l in out.decode().splitlines() if "states generated" in l][-1:]
        # Bytes, so that Windows gives the prompt "e" and not "e\r".
        want = counts(subprocess.run(options + ["P"], cwd=tmp, input=b"e\n", capture_output=True).stdout)
        for _ in range(5):
            run, n = None, 0
            with subprocess.Popen(options + EVERY + ["P"], cwd=tmp, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
                p.stdin.write(b"e\n")
                p.stdin.close()
                for line in p.stdout:
                    if line.startswith(b"Checkpointing of run "):
                        run = line.decode().removeprefix("Checkpointing of run ").strip()
                    n += line.startswith(b"Checkpointing completed")
                    if n == 2:   # the states were marked at the first one expanded
                        p.send_signal(signal.SIGKILL)
                        break
            # Killed mid-search: one that ended first exits 0, its checkpoint gone.
            if n == 2 and p.returncode != 0 and (Path(tmp) / run / "checkpoint").exists():
                break
        else:
            print(f"picked -workers {workers}: no checkpoint left to recover, five times (run {run}, {n} checkpoints, exit {p.returncode})")
            return False
        # No answer to give: the recovered check must not ask again.
        r = subprocess.run(options + ["-recover", run, "P"], cwd=tmp, stdin=subprocess.DEVNULL, capture_output=True)
        if not want or counts(r.stdout) != want:
            print(f"picked -workers {workers}: want {want}, recovered {counts(r.stdout)} (run {run}, {n} checkpoints, exit {r.returncode}) {r.stderr.decode()[-300:]}")
            return False
    return True


def forks(engine):
    """Whether the engine takes workers on other machines: a build that
    cannot fork (native Windows) refuses -coordinator."""
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp, socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = str(s.getsockname()[1])
        s.close()
        (Path(tmp) / "F.tla").write_text("---- MODULE F ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n")
        (Path(tmp) / "F.cfg").write_text("INIT Init\nNEXT Next\n")
        try:   # one that can fork waits for workers; one that cannot refuses at once
            subprocess.run(engine + ["-coordinator", port, "F"], cwd=tmp, capture_output=True, timeout=10)
        except subprocess.TimeoutExpired:
            return True
        return False


def main():
    sys.stdout.reconfigure(line_buffering=True)
    os.environ["MANYAN_DIST_LEVEL"] = "1"   # every level sent to workers that join
    engine = shlex.split(sys.argv[1])
    engine[0] = str(Path(engine[0]).resolve())
    cases = CASES if forks(engine) else [c for c in CASES if "-coordinator" not in c[1] and isinstance(c[2], int)]
    if len(cases) < len(CASES):   # nor limits a file's size, or runs a shell's gzip
        print(f"recover: {len(CASES) - len(cases)} cases with -coordinator or a checkpoint not written left out: this build cannot fork")
    shard, shards = map(int, os.environ.get("RECOVER_SHARD", "0/1").split("/"))
    mine = lambda i: i % shards == shard
    cases = [c for i, c in enumerate(cases) if mine(i)]
    passed = 0
    for config, checkpointing, last, recovering in cases:
        start = time.monotonic()
        # "fails" and "leads" checkpoint before a check of liveness fails them:
        # not one from the first 1024 states (#1307), as "prefix" does.
        os.environ["MANYAN_LIVE_LEVEL"] = "1048576" if config in ("fails", "leads") else "1024" if config == "prefix" else ""
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
            (Path(tmp) / "R.tla").write_text(MODEL)
            (Path(tmp) / "R.cfg").write_text(CONFIGS[config])
            err = []
            def check(options):   # each its own trace spec and time
                with joined(engine + options + ["R"]) as command:
                    p = subprocess.run(command, cwd=tmp, capture_output=True, text=True)
                    err[:] = [f"exit {p.returncode}", *p.stderr.splitlines()[-3:]]
                    out = re.sub(r"(?m)^Progress\(.*\n", "", p.stdout)   # each minute, as under the sanitizers
                    out = re.sub(r"(_Possible\w*?_)\d+", r"\1N", out)
                    return re.sub(r"\d{4}-\d\d-\d\d \d\d:\d\d:\d\d", "TIME", re.sub(r"_TTrace_\d+", "_TTrace_N", out))
            extra = [] if config == "invariant" else ["-deadlock"]
            want = [l for l in check(extra + recovering).splitlines() if not l.startswith("Finished computing initial")]
            command = engine + extra + checkpointing + ["R"]
            run = killed(command, tmp, last) if isinstance(last, int) else gzip_stopped(command, tmp) if last else unwritten(command, tmp)
            got = check(extra + recovering + ["-recover", run]).splitlines() if run else []
            same = len(got) >= 3 and got[1].startswith("Starting recovery") and got[2].startswith("Recovery completed") and got[:1] + got[3:] == want
            passed += bool(same)
            if not same:
                print(f"FAIL {config} {' '.join(checkpointing)} / {' '.join(recovering)}: " + (f"{got[:3]} {err}" if run else f"no checkpoint {last}"))
        print(f"recover: {config} {' '.join(checkpointing)} / {' '.join(recovering)}: {time.monotonic() - start:.1f} s")
    os.environ.pop("MANYAN_LIVE_LEVEL", None)
    total = len(cases)
    for i, (name, test) in enumerate((("damaged", damaged), ("let go", let_go), ("left behind", left_behind), ("picked", picked), ("simulated", simulated), ("disk full", disk_full))):
        if not mine(len(CASES) + i):
            continue
        start = time.monotonic()
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
            (Path(tmp) / "R.tla").write_text(MODEL.replace("x < 60 /\\ y < 60 /\\ w < 60", "x < 600 /\\ y < 600 /\\ w < 600") if name == "disk full" else MODEL)
            (Path(tmp) / "R.cfg").write_text(CONFIGS["deadlock" if name == "disk full" else "invariant"])
            ok = test(engine, tmp) if forks(engine) or test is not left_behind else None
        if ok is None:
            print(f"recover: {name} left out: " + ("this build cannot fork" if name == "left behind" else "no small disk to fill"))
            continue
        total += 1
        passed += ok
        if not ok:
            print(f"FAIL {name}")
        print(f"recover: {name}: {time.monotonic() - start:.1f} s")
    print(f"recover {passed:>21}/{total}")
    sys.exit(passed != total)


main()
