"""A worker that dies ends the check: the search reports it and exits, as
for one that stops, instead of waiting for it forever.

usage: worker_death.py MANYAN

Each case checks a model with workers and kills one of them with SIGKILL,
as the system does out of memory, a few seconds in: while it expands a
batch, or while it waits on its pipe as the search expands small levels
alone. The check must print "a worker stopped" and exit 255 within a
minute, with no worker left.

A worker that joins (-join) and dies leaves the check to others: the
joined case kills the only one, and one that joins after it must be given
states. One stopped (SIGSTOP), as a machine gone without a word, is
dropped once silent a minute, and the check ends as without it. And an
error the search finds as it expands a state a worker gave back ends the
check at once, not once the workers are through the level.

A joined worker whose coordinator is killed says so and exits 255; one
told the check ended exits 0. A peer that is no worker (another byte
order) is dropped, and a coordinator out of files to take workers with
warns and waits instead of spinning. A check ended by SIGTERM as -jit
builds leaves nothing it started: no worker, compiler or file. A coordinator that
names a file by a path, not a name, has no file of the worker's written or removed.
"""
import os
import random
import re
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

CASES = {   # a model, and the seconds before a worker is killed, None for once they idle
    # levels of 30000 states, each state slow: the workers are busy
    "busy": ("""---- MODULE D ----
EXTENDS Naturals
VARIABLE x, y
Init == x \\in 1..30000 /\\ y = 0
Next == y < 40 /\\ y' = y + 1 /\\ x' = x /\\ \\A i \\in 1..2000 : i * x # 0
====
""", 3),
    # two levels of 30000 states, then of one slow state (the search's
    # alone, the workers waiting), then of 30000 again: killed once the
    # workers have stopped working
    "idle": ("""---- MODULE D ----
EXTENDS Naturals
VARIABLE x, y
Init == x \\in 1..30000 /\\ y = 0
Next == /\\ y < 30
        /\\ x = 0 => \\A i \\in 1..10000000 : i # y + 100000000
        /\\ y' = y + 1
        /\\ x' \\in IF y = 1 THEN {0} ELSE IF y = 25 THEN 1..30000 ELSE {x}
====
""", None),
}


def children(pid):
    out = subprocess.run(["pgrep", "-P", str(pid)], capture_output=True, text=True).stdout
    return [int(p) for p in out.split()]


def idle(pid):
    """Waits until pid has workers and they have used no CPU for half a
    second, for at most a minute."""
    def cpu():   # Linux's ps gives whole seconds: its /proc, ticks
        kids = children(pid)
        if Path("/proc").exists():
            return sum(sum(map(int, Path(f"/proc/{k}/stat").read_text().rsplit(")", 1)[1].split()[11:13])) for k in kids
                       if Path(f"/proc/{k}/stat").exists())
        out = subprocess.run(["ps", "-o", "time=", "-p", ",".join(map(str, kids))], capture_output=True, text=True).stdout if kids else ""
        return sum(float(m) * 60 + float(s) for m, s in (t.split(":")[-2:] for t in out.split()))
    last, still, end = cpu(), 0, time.monotonic() + 60
    while time.monotonic() < end and still < 5:
        time.sleep(0.1)
        now = cpu()
        still = still + 1 if now == last and children(pid) else 0
        last = now


def case(engine, model, after):
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "D.tla").write_text(model)
        (Path(tmp) / "D.cfg").write_text("INIT Init\nNEXT Next\n")
        p = subprocess.Popen(engine + ["-workers", "3", "-deadlock", "D"], cwd=tmp, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, text=True, start_new_session=True)
        if after:
            time.sleep(after)
        else:
            idle(p.pid)
        kids = children(p.pid)
        for _ in range(30):   # the search restarts them as its tables grow
            if kids:
                break
            time.sleep(0.1)
            kids = children(p.pid)
        if not kids:
            p.kill()
            out, err = p.communicate()
            return f"no workers, exit {p.returncode}: {(out + err)[-300:]!r}"
        os.kill(kids[0], signal.SIGKILL)
        try:
            _, err = p.communicate(timeout=300)
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
            p.communicate()
            return "still running five minutes after"
        left = children(p.pid)
        if p.returncode != 255 or "a worker stopped" not in err or left:
            return f"exit {p.returncode}, {err.strip()!r}, workers left {left}"
        return None


def joined(engine):
    model = CASES["busy"][0].replace("y < 40", "y < 20")
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "D.tla").write_text(model)
        (Path(tmp) / "D.cfg").write_text("INIT Init\nNEXT Next\n")
        port = free_port()
        search = subprocess.Popen(engine + ["-coordinator", port, "-deadlock", "D"], cwd=tmp, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, start_new_session=True)
        join = engine + ["-join", f"127.0.0.1:{port}", "-workers", "2"]
        first = subprocess.Popen(join, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
        time.sleep(2)
        os.killpg(first.pid, signal.SIGKILL)
        first.wait()
        time.sleep(1)
        late = subprocess.Popen(join, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, start_new_session=True)
        try:
            out, _ = search.communicate(timeout=120)
            _, said = late.communicate(timeout=10)
        except subprocess.TimeoutExpired:
            for p in (search, late):
                try:
                    os.killpg(p.pid, signal.SIGKILL)
                except OSError:
                    pass
                p.communicate()
            return "the late worker still running ten seconds after the check"
        served = sum(int(n) for n in re.findall(r"this worker expanded (\d+) states", said))
        if search.returncode or "630000 distinct states found" not in out or not served or late.returncode:
            return f"exit {search.returncode}, the late worker expanded {served} states: {said.strip()!r}"
        return None


def stopped(engine):
    with tempfile.TemporaryDirectory() as tmp:
        search, port = coordinated(engine, CASES["busy"][0].replace("y < 40", "y < 20"), tmp)
        worker = subprocess.Popen(engine + ["-join", f"127.0.0.1:{port}"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                  start_new_session=True)
        time.sleep(3)
        os.killpg(worker.pid, signal.SIGSTOP)
        try:
            out, err = search.communicate(timeout=180)
        except subprocess.TimeoutExpired:
            ended(search, worker)
            return "the check still running three minutes after its worker stopped"
        ended(worker)
        if search.returncode or "630000 distinct states found" not in out or "a worker stopped answering" not in err:
            return f"exit {search.returncode}: {err.strip()!r}"
        return None


def free_port():
    """A port free on every address, below those the system gives out, as distributed.py's: one of those,
    released for a coordinator, can be taken before it listens (#1534), and its worker then tries for a minute."""
    while True:
        port = random.randrange(20000, 32000)
        with socket.socket() as s:
            try:
                s.bind(("", port))
                return str(port)
            except OSError:
                pass


def coordinated(engine, model, tmp, options=(), more=""):
    """A coordinator of model on a port of its own, and the port."""
    (Path(tmp) / "D.tla").write_text(model)
    (Path(tmp) / "D.cfg").write_text("INIT Init\nNEXT Next\n" + more)
    port = free_port()
    return subprocess.Popen(engine + ["-coordinator", port, "-deadlock", "D"], cwd=tmp, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, text=True, start_new_session=True, **dict(options)), port


def ended(*ps):
    for p in ps:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except OSError:
            pass
        p.communicate()


def gone(engine):
    with tempfile.TemporaryDirectory() as tmp:
        search, port = coordinated(engine, CASES["busy"][0], tmp)
        worker = subprocess.Popen(engine + ["-join", f"127.0.0.1:{port}"], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                                  text=True, start_new_session=True)
        time.sleep(3)
        os.killpg(search.pid, signal.SIGKILL)
        try:
            _, said = worker.communicate(timeout=10)
        except subprocess.TimeoutExpired:
            ended(search, worker)
            return "the worker still running ten seconds after its coordinator was killed"
        ended(search)
        if worker.returncode != 255 or "the coordinator is gone" not in said:
            return f"the worker exited {worker.returncode}: {said.strip()!r}"
        return None


def stuck(**ps):
    """Which of ps still run, where, by macOS's sample, and what each printed to stderr (#1534)."""
    said = []
    running = [name for name, p in ps.items() if p.poll() is None]
    for name in running:
        if sys.platform == "darwin":
            said.append(subprocess.run(["sample", str(ps[name].pid), "1"], capture_output=True, text=True).stdout[:6000])
    for name, p in ps.items():
        p.kill()
        err = p.communicate(timeout=30)[1]   # with a timeout: so ended() may communicate again
        said.append(f"{name} exit {p.returncode}: {err[-1000:]!r}")
    return f"{', '.join(running) or 'neither'} still running\n" + "\n".join(said)


def violated(engine):
    """A check that ends on a violation, batches out, lets its worker exit 0; several times, as the end is raced."""
    model = """---- MODULE D ----
EXTENDS Naturals, FiniteSets
VARIABLE x, d
Init == x = 1 /\\ d = 0
Next == d < 16 /\\ d' = d + 1 /\\ x' \\in {2 * x, 2 * x + 1} /\\ Cardinality(SUBSET (1..12)) > 0
Inv == x # 40000
====
"""
    for _ in range(10):
        with tempfile.TemporaryDirectory() as tmp:
            search, port = coordinated(engine, model, tmp, more="INVARIANT Inv\n")
            worker = subprocess.Popen(engine + ["-join", f"127.0.0.1:{port}"], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
            try:
                search.communicate(timeout=60)
                said = worker.communicate(timeout=20)[1]
            except subprocess.TimeoutExpired:
                return stuck(search=search, worker=worker)
            finally:
                ended(search, worker)
        if search.returncode != 12 or worker.returncode != 0:
            return f"coordinator {search.returncode}, worker {worker.returncode}: {said!r}"
    return None


def claimed(engine):
    """A worker that dies holding a claim others wait on, as -coverage's do, forced by MANYAN_DIE_CLAIMED: the
    check ends, whether the search stops the level at a violation or at an error it could not evaluate."""
    # The first batch claims nothing (with -coverage a state that violates an invariant is claimed too), so the
    # search stops while the others wait on the dead one's claim: all successors are one state.
    model = """---- MODULE D ----
EXTENDS Naturals
VARIABLE x, y
Init == x \\in 1..3000 /\\ y = 0
Next == y < 1 /\\ y' = 1 /\\ IF x > 32 THEN x' = 0 ELSE %s
====
"""
    for first, said in (("FALSE", "a worker stopped"), ("x = 1 /\\ x' = 1 \\div 0", "")):
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "D.tla").write_text(model % first)
            (Path(tmp) / "D.cfg").write_text("INIT Init\nNEXT Next\n")
            p = subprocess.Popen(engine + ["-workers", "4", "-coverage", "999", "D"], cwd=tmp, stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, text=True, start_new_session=True, env=dict(os.environ, MANYAN_DIE_CLAIMED="1"))
            try:
                err = p.communicate(timeout=60)[1]
            except subprocess.TimeoutExpired:
                return f"{first}: still running after a minute"
            finally:
                ended(p)
        if not p.returncode or said not in err:
            return f"{first}: exit {p.returncode}: {err[-300:]!r}"
    return None


def stranger(engine):
    with tempfile.TemporaryDirectory() as tmp:
        search, port = coordinated(engine, CASES["busy"][0].replace("y < 40", "y < 3"), tmp)
        time.sleep(0.5)
        with socket.create_connection(("127.0.0.1", int(port))) as peer:   # a hello's length as the other byte order reads it
            peer.sendall(b"H" + (13 << 56).to_bytes(8, sys.byteorder) + b"manyan 0.0.0")
            time.sleep(0.5)
            worker = subprocess.Popen(engine + ["-join", f"127.0.0.1:{port}"], stdout=subprocess.DEVNULL,
                                      stderr=subprocess.DEVNULL, start_new_session=True)
            try:
                out, err = search.communicate(timeout=120)
            except subprocess.TimeoutExpired:
                ended(search, worker)
                return "the check still running two minutes after"
        ended(worker)
        if search.returncode or "another byte order" not in err or "distinct states found" not in out:
            return f"exit {search.returncode}: {err.strip()!r}"
        return None


def unasked(engine):
    """A peer that answers a batch it was not given is dropped, not given more; the check goes on with a worker."""
    with tempfile.TemporaryDirectory() as tmp:
        search, port = coordinated(engine, CASES["busy"][0].replace("y < 40", "y < 3"), tmp)
        time.sleep(0.5)
        version = subprocess.run(engine + ["-version"], capture_output=True, text=True).stdout.split()[-1]

        def message(kind, body):
            return kind + struct.pack("<Q", len(body)) + body
        with socket.create_connection(("127.0.0.1", int(port))) as peer:
            peer.settimeout(30)
            peer.sendall(message(b"H", f"manyan {version}".encode()))
            peer.sendall(message(b"R", struct.pack("<IQ", 0, 0xcbf29ce484222325)))   # it has no string
            peer.sendall(message(b"D", struct.pack("<II", 0xffffffff, 0)))
            try:
                while peer.recv(1 << 20):
                    pass
            except ConnectionResetError:
                pass
            except socket.timeout:
                ended(search)
                return "the peer still connected after 30 s"
        worker = subprocess.Popen(engine + ["-join", f"127.0.0.1:{port}"], stdout=subprocess.DEVNULL,
                                  stderr=subprocess.DEVNULL, start_new_session=True)
        try:
            out, err = search.communicate(timeout=120)
        except subprocess.TimeoutExpired:
            return "the check still running two minutes after"
        finally:
            ended(search, worker)
        if search.returncode or "a batch it was not given" not in err or "distinct states found" not in out:
            return f"exit {search.returncode}: {err.strip()!r}"
        return None


def unfiled(engine):
    def few():
        import resource
        resource.setrlimit(resource.RLIMIT_NOFILE, (64, 64))
    with tempfile.TemporaryDirectory() as tmp:
        search, port = coordinated(engine, CASES["busy"][0], tmp, {"preexec_fn": few})
        time.sleep(0.5)
        peers = []
        try:
            for _ in range(100):   # more than it has files for, none of them a worker
                peers.append(socket.create_connection(("127.0.0.1", int(port))))
            time.sleep(1)
            before = cpu(search.pid)
            time.sleep(3)
            spent = cpu(search.pid) - before
        finally:
            for s in peers:
                s.close()
            os.killpg(search.pid, signal.SIGKILL)
            _, err = search.communicate()
        if spent >= 0.5 or "cannot take a worker" not in err:
            return f"{spent:.1f} s of CPU in 3 s: {err.strip()!r}"
        return None


def cpu(pid):
    """The CPU seconds pid has used."""
    if Path(f"/proc/{pid}/stat").exists():
        return sum(map(int, Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()[11:13])) / os.sysconf("SC_CLK_TCK")
    out = subprocess.run(["ps", "-o", "time=", "-p", str(pid)], capture_output=True, text=True).stdout.split()
    return sum(float(m) * 60 + float(s) for m, s in (t.split(":")[-2:] for t in out))


def interrupted(engine):
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "D.tla").write_text(CASES["busy"][0])
        (Path(tmp) / "D.cfg").write_text("INIT Init\nNEXT Next\n")
        jit = Path(tmp) / "jit"
        jit.mkdir()
        cc = Path(tmp) / "cc.sh"   # a compiler that takes its time
        cc.write_text(f"#!/bin/sh\necho $$ > {tmp}/cc.pid\nsleep 60\nexec cc \"$@\"\n")
        cc.chmod(0o755)
        env = dict(os.environ, TMPDIR=str(jit), MANYAN_JIT_CC=str(cc), MANYAN_JIT_AFTER="0")
        search = subprocess.Popen(engine + ["-workers", "2", "-jit", "-deadlock", "D"], cwd=tmp, env=env, stdout=subprocess.DEVNULL,
                                  stderr=subprocess.DEVNULL, start_new_session=True)
        for _ in range(100):
            if (Path(tmp) / "cc.pid").exists() and children(search.pid):
                break
            time.sleep(0.1)
        else:
            ended(search)
            return "no build of -jit with workers began"
        compiler = int((Path(tmp) / "cc.pid").read_text())
        search.send_signal(signal.SIGTERM)
        search.wait()
        time.sleep(5)
        left = []
        for what, alive in (("a worker", lambda: os.killpg(search.pid, 0)), ("the compiler", lambda: os.kill(compiler, 0))):
            try:
                alive()
                left.append(what)
            except OSError:
                pass
        left += [f.name for f in jit.iterdir()]
        for kill in (lambda: os.killpg(search.pid, signal.SIGKILL), lambda: os.kill(compiler, signal.SIGKILL)):
            try:
                kill()
            except OSError:
                pass
        return f"left after SIGTERM: {left}" if left else None


def error(engine):
    model = """---- MODULE D ----
EXTENDS Naturals
VARIABLES x, c
Init == x = 0 /\\ c = 0
Next == \\/ c = 0 /\\ x' \\in 0..5999 /\\ c' = 1
        \\/ c = 1 /\\ x' = (IF x = 3 THEN 1 \\div 0 ELSE x) /\\ c' = 2 /\\ \\A i \\in 1..(400000 + x) : i # 0
====
"""
    def run(model):   # the seconds it took, and how it ended
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "D.tla").write_text(model)
            (Path(tmp) / "D.cfg").write_text("INIT Init\nNEXT Next\n")
            start = time.monotonic()
            try:
                p = subprocess.run(engine + ["-workers", "3", "-deadlock", "D"], cwd=tmp, capture_output=True, text=True, timeout=300)
            except subprocess.TimeoutExpired:
                p = subprocess.CompletedProcess([], "killed", "", "")
            return time.monotonic() - start, p
    level, _ = run(model.replace("1 \\div 0", "x"))   # the whole level, as the workers expanded it after the error
    took, p = run(model)
    if p.returncode != 255 or "The second argument of \\div is 0" not in p.stdout or took > level / 3:
        return f"exit {p.returncode} after {took:.1f} s, the level without the error {level:.1f} s"
    return None


def named(engine, prefix=b""):
    """A coordinator names a file by a path, or after a NUL: the worker, which was not told -allow-io, keeps to
    its own directory."""
    u32 = lambda n: struct.pack("<I", n)
    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp) / "precious.txt"
        target.write_text("the worker user's own file")
        srv = socket.socket()
        srv.bind(("127.0.0.1", 0))
        srv.listen(1)
        worker = subprocess.Popen(engine + ["-join", f"127.0.0.1:{srv.getsockname()[1]}"], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        srv.settimeout(10)
        peer, _ = srv.accept()
        peer.settimeout(10)
        peer.recv(4096)
        name, text = prefix + str(target).encode(), b"written by the coordinator's file name"
        payload = struct.pack("<Q", 0) + u32(1) + u32(1) + b"F" + u32(len(name)) + name + u32(len(text)) + text
        peer.sendall(b"S" + struct.pack("<Q", len(payload)) + payload)
        try:
            worker.communicate(timeout=15)
        except subprocess.TimeoutExpired:
            worker.kill()
            worker.communicate()
        return None if target.exists() and target.read_text() == "the worker user's own file" else "the worker wrote or removed a file the coordinator named by its path"


def overlong(engine):
    """A coordinator's lengths reach past its message: the worker refuses the model, reading no further."""
    u32 = lambda n: struct.pack("<I", n)
    start = struct.pack("<Q", 0)
    huge = 0x7fffffff
    payloads = {
        "an argument count": start + u32(huge),
        "an argument": start + u32(1) + u32(huge) + b"x",
        "a skipped argument": start + u32(2) + u32(7) + b"-result" + u32(huge),
        "a file name": start + u32(0) + u32(huge) + b"x",
        "a file": start + u32(0) + u32(1) + b"M" + u32(huge) + b"x",
        "a half length": start + u32(0) + b"\1\0",
    }
    for what, payload in payloads.items():
        srv = socket.socket()
        srv.bind(("127.0.0.1", 0))
        srv.listen(1)
        worker = subprocess.Popen(engine + ["-join", f"127.0.0.1:{srv.getsockname()[1]}"], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        srv.settimeout(10)
        peer, _ = srv.accept()
        peer.settimeout(10)
        peer.recv(4096)
        peer.sendall(b"S" + struct.pack("<Q", len(payload)) + payload)
        try:
            err = worker.communicate(timeout=30)[1]
        except subprocess.TimeoutExpired:
            worker.kill()
            err = worker.communicate()[1]
        peer.close()
        srv.close()
        if worker.returncode != 255 or b"cut short" not in err:
            return f"{what}: exit {worker.returncode}, {err[-200:]!r}"
    return None


def main():
    engine = [str(Path(sys.argv[1]).resolve())]
    cases = {name: lambda m=model, a=after: case(engine, m, a) for name, (model, after) in CASES.items()}
    cases["joined"] = lambda: joined(engine)
    cases["stopped"] = lambda: stopped(engine)
    cases["error"] = lambda: error(engine)
    cases["coordinator gone"] = lambda: gone(engine)
    cases["violation"] = lambda: violated(engine)
    cases["claimed"] = lambda: claimed(engine)
    cases["stranger"] = lambda: stranger(engine)
    cases["unasked"] = lambda: unasked(engine)
    cases["no files"] = lambda: unfiled(engine)
    cases["interrupted"] = lambda: interrupted(engine)
    cases["named file"] = lambda: named(engine)
    cases["named after a NUL"] = lambda: named(engine, b"x\0")
    cases["overlong"] = lambda: overlong(engine)
    passed = 0
    for name, run in cases.items():
        failed = run()
        passed += failed is None
        if failed:
            print(f"FAIL {name}: {failed}")
    print(f"worker death {passed:>16}/{len(cases)}")
    sys.exit(passed != len(cases))


main()
