"""Run Manyan as a coordinator with a worker that joins it, for the test runners.

usage: distributed.py MANYAN [ARGS]

Runs `MANYAN -coordinator PORT ARGS` and `MANYAN -join localhost:PORT
-workers 2 -allow-io` on a free port, both in one environment, with every
level, however small, sent to the workers (MANYAN_DIST_LEVEL=1), and exits
as the coordinator does: its output must be a one-process run's. With
MANYAN_DIST_SERVED=FILE, the states the workers expanded are added to
FILE, a line each run: a coordinator that checked every model alone would
print the same.
A model whose module has a line `\\* no-coordinator: WHY` runs as MANYAN alone.
"""
import fcntl
import os
import re
import signal
import socket
import subprocess
import sys
import tempfile

manyan, args = sys.argv[1], sys.argv[2:]
for arg in args:
    if os.path.isfile(arg + ".tla"):
        with open(arg + ".tla", "rb") as module:
            if re.search(rb"^\\\* no-coordinator: ", module.read(), flags=re.M):
                os.execv(manyan, [manyan] + args)
# A port of this process's own, below the ones the system gives out (from
# 32768 on Linux, 49152 on macOS): a free one it gives out, released for the
# coordinator, may be given to another test's connection meanwhile, and so
# may one of ours past 32768, where 40288 was taken so (#239). Free on every
# address, as the coordinator binds it. Another process can still take it
# before the coordinator does (#764): a lock keeps the runs of this script
# apart, and a port lost to anything else is tried again with the next.
def free(port):
    with socket.socket() as s:
        try:
            return s.bind(("", port)) or True
        except OSError:
            return False


def ports():
    for i in range(12000):
        port = 20000 + (os.getpid() + i) % 12000
        # held while this process runs; one user's, so a lock another left in a
        # shared /tmp, which this user cannot open, takes no port from it
        lock = os.open(os.path.join(tempfile.gettempdir(), f"manyan-distributed-{os.getuid()}-{port}.lock"), os.O_CREAT | os.O_RDWR, 0o600)
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            os.close(lock)
            continue
        if free(port):
            yield port
        else:
            os.close(lock)


def run(port, out):
    """The coordinator's status on port, its output in out, and what the worker said."""
    with tempfile.TemporaryFile() as said:
        worker = subprocess.Popen([manyan, "-join", f"127.0.0.1:{port}", "-workers", "2", "-allow-io"], env=env,
                                  start_new_session=True, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=said)
        try:   # one stream, as the test runners read it
            status = subprocess.call([manyan, "-coordinator", str(port)] + args, env=env, stdout=out, stderr=out)
            if not lost(port, out):
                worker.wait(0.5)   # they leave as the coordinator closes, saying what they did
        except subprocess.TimeoutExpired:
            pass
        finally:
            try:
                os.killpg(worker.pid, signal.SIGKILL)   # and the workers it forked
            except OSError:   # they have left: macOS says EPERM of a group of zombies
                pass
            worker.wait()
        said.seek(0)
        return status, said.read()


def lost(port, out):
    out.seek(0)
    return f"manyan: cannot listen on port {port}:".encode() in out.read()


env = dict(os.environ, MANYAN_DIST_LEVEL="1")
status = None
for port, _ in zip(ports(), range(5)):
    with tempfile.TemporaryFile() as out:
        status, said = run(port, out)
        again = lost(port, out)
        out.seek(0)
        output = out.read()
    if not again:
        break
else:
    if status is None:
        sys.exit("distributed.py: no free port below 32768")
sys.stdout.buffer.write(output)
sys.stdout.flush()
served = sum(int(n) for n in re.findall(rb"this worker expanded (\d+) states", said))
if os.environ.get("MANYAN_DIST_SERVED"):
    with open(os.environ["MANYAN_DIST_SERVED"], "a") as log:
        log.write(f"{served}\n")
sys.exit(status)
