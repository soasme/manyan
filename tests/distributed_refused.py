"""-coordinator whose every -join worker refuses the model says why each did
and fails, rather than waiting for ever (#1676).

usage: distributed_refused.py MANYAN

The workers join a model checked with -allow-io without -allow-io, which is
the refusal. MANYAN_DIST_GRACE shortens the minute the coordinator gives
another to join.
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
    env = dict(os.environ, MANYAN_DIST_LEVEL="1", MANYAN_DIST_GRACE="3")
    for options in [], ["-partitions", "1"]:
        for tries in range(5):
            with socket.socket() as s:
                s.bind(("127.0.0.1", 0))
                port = s.getsockname()[1]   # which another may take before the coordinator does
            c = subprocess.Popen([manyan, "-coordinator", str(port), *options, "-allow-io", "M"], cwd=d, env=env,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            said = []
            try:
                for i in range(2):
                    w = subprocess.run([manyan, "-join", f"127.0.0.1:{port}"], cwd=d, env=env,
                                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=90)
                    said.append(w.stdout)
                out = c.communicate(timeout=30)[0]
            except subprocess.TimeoutExpired:
                c.kill()
                out = c.communicate()[0]
                if "cannot listen" not in out:
                    sys.exit(f"distributed_refused.py: FAILED: {options}: the check did not end:\n{out}{''.join(said)}")
            finally:
                if c.poll() is None:
                    c.kill()
            if "cannot listen" not in out:
                break
        why = out.partition("no worker that joined could load the model:")[2]
        if c.returncode == 0 or why.count("join with -allow-io to let it run programs here") != 2 \
                or any("join with -allow-io" not in s for s in said):
            sys.exit(f"distributed_refused.py: FAILED: {options}: exit {c.returncode}:\n{out}{''.join(said)}")
print("distributed_refused.py: passed")
