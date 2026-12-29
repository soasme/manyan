"""-coordinator with -fpstop: the workers, which keep no fingerprint set,
load the model and the check ends (#1676).

usage: distributed_fpstop.py MANYAN

A worker was sent -fpstop without its -metadir and refused the model; the
coordinator then waited for another for ever.
"""
import os
import socket
import subprocess
import sys
import tempfile

manyan = os.path.abspath(sys.argv[1])

with tempfile.TemporaryDirectory() as d:
    with open(os.path.join(d, "M.tla"), "w") as f:
        f.write("---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 5000\n====\n")
    with open(os.path.join(d, "M.cfg"), "w") as f:
        f.write("INIT Init\nNEXT Next\n")
    for tries in range(5):
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]   # which another may take before the coordinator does
        # every level, however small, goes to the worker
        env = dict(os.environ, MANYAN_DIST_LEVEL="1")
        c = subprocess.Popen([manyan, "-coordinator", str(port), "-metadir", "md", "-fpstop", "M"], cwd=d, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        w = subprocess.Popen([manyan, "-join", f"127.0.0.1:{port}"], cwd=d, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        try:
            said = w.communicate(timeout=60)[0]
            out = c.communicate(timeout=60)[0]
        except subprocess.TimeoutExpired:
            c.kill(), w.kill()
            out, said = c.communicate()[0], w.communicate()[0]
            if "cannot listen" not in out:
                sys.exit(f"distributed_fpstop.py: FAILED: the check did not end:\n{out}{said}")
        finally:
            for p in c, w:
                if p.poll() is None:
                    p.kill()
        if "cannot listen" not in out:
            break
    if c.returncode != 0 or w.returncode != 0 or "5000 distinct states found" not in out:
        sys.exit(f"distributed_fpstop.py: FAILED: exit {c.returncode}, the worker's {w.returncode}:\n{out}{said}")
print("distributed_fpstop.py: passed")
