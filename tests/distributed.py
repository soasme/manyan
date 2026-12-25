"""Run Manyan as a coordinator with a worker that joins it, for the test runners.

usage: distributed.py MANYAN [ARGS]

Runs `MANYAN -coordinator PORT ARGS` and `MANYAN -join localhost:PORT
-workers 2 -allow-io` on a free port, both in one environment, with every
level, however small, sent to the workers (MANYAN_DIST_LEVEL=1), and exits
as the coordinator does: its output must be a one-process run's. With
MANYAN_DIST_SERVED=FILE, the states the workers expanded are added to
FILE, a line each run: a coordinator that checked every model alone would
print the same.
"""
import os
import re
import signal
import socket
import subprocess
import sys
import tempfile

manyan, args = sys.argv[1], sys.argv[2:]
# A port of this process's own, below the ones the system gives out (from
# 32768 on Linux, 49152 on macOS): a free one it gives out, released for the
# coordinator, may be given to another test's connection meanwhile, and so
# may one of ours past 32768, where 40288 was taken so (#239). Free on every
# address, as the coordinator binds it.
def free(port):
    with socket.socket() as s:
        try:
            return s.bind(("", port)) or True
        except OSError:
            return False


port = next((p for i in range(12000) if free(p := 20000 + (os.getpid() + i) % 12000)), None)
if port is None:
    sys.exit("distributed.py: no free port below 32768")
env = dict(os.environ, MANYAN_DIST_LEVEL="1")
with tempfile.TemporaryFile() as said:
    worker = subprocess.Popen([manyan, "-join", f"127.0.0.1:{port}", "-workers", "2", "-allow-io"], env=env,
                              start_new_session=True, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=said)
    try:
        status = subprocess.call([manyan, "-coordinator", str(port)] + args, env=env)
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
    served = sum(int(n) for n in re.findall(rb"this worker expanded (\d+) states", said.read()))
if os.environ.get("MANYAN_DIST_SERVED"):
    with open(os.environ["MANYAN_DIST_SERVED"], "a") as log:
        log.write(f"{served}\n")
sys.exit(status)
