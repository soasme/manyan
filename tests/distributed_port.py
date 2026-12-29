"""distributed.py tries another port where its coordinator's was taken
after it looked (#764).

usage: distributed_port.py MANYAN

Its MANYAN is a script that, the first time it coordinates, holds the port
it is given, then runs the real one.
"""
import os
import subprocess
import sys
import tempfile
import tmpdirs  # noqa: E402,F401  (#1744)

manyan = os.path.abspath(sys.argv[1])
here = os.path.dirname(os.path.abspath(__file__))

TAKER = f"""#!{sys.executable}
import os, socket, subprocess, sys
args, taken = sys.argv[1:], os.path.join(os.path.dirname(__file__), "taken")
if args[0] == "-coordinator" and not os.path.exists(taken):
    open(taken, "w").write(args[1])
    dual = socket.has_dualstack_ipv6()   # as a coordinator holds one
    with socket.create_server(("", int(args[1])), family=socket.AF_INET6 if dual else socket.AF_INET, dualstack_ipv6=dual):
        sys.exit(subprocess.call([{manyan!r}] + args))
os.execv({manyan!r}, [{manyan!r}] + args)
"""

with tempfile.TemporaryDirectory() as d:
    taker = os.path.join(d, "manyan")
    with open(taker, "w") as f:
        f.write(TAKER)
    os.chmod(taker, 0o755)
    with open(os.path.join(d, "M.tla"), "w") as f:
        f.write("---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\n====\n")
    with open(os.path.join(d, "M.cfg"), "w") as f:
        f.write("INIT Init\nNEXT Next\n")
    r = subprocess.run([sys.executable, os.path.join(here, "distributed.py"), taker, "M"], cwd=d,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120)
    ok = (os.path.exists(os.path.join(d, "taken")) and r.returncode == 0
          and "No error has been found" in r.stdout and "cannot listen" not in r.stdout)
if not ok:
    sys.exit(f"distributed_port.py: FAILED, exit {r.returncode}:\n{r.stdout}")
print("distributed_port.py: passed")
