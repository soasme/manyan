"""-partitions: workers that keep the states, one partition each.

usage: partitions.py MANYAN

Each model is checked alone and with a coordinator and its partitions on
this machine: the exit status, the counts of a complete run, the length of
a trace, and what each side held.
"""
import difflib
import os
import re
import socket
import subprocess
import sys
import tempfile
import time

manyan = os.path.abspath(sys.argv[1])


def check(cond, what):
    if not cond:
        sys.exit(f"partitions.py: FAILED: {what}")


def free_port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def model(d, name, inv, deadlock="FALSE", top=31, extra=""):
    step = lambda v, others: f"{v} < {top} /\\ {v}' = {v} + 1 /\\ UNCHANGED <<{others}, s>>"
    with open(os.path.join(d, name + ".tla"), "w") as f:
        f.write(f"""---- MODULE {name} ----
EXTENDS Naturals, TLC
VARIABLES a, b, c, s
Init == a = 0 /\\ b = 0 /\\ c = 0 /\\ s = "start"
Next == \\/ {step("a", "b, c")}
        \\/ {step("b", "a, c")}
        \\/ {step("c", "a, b")}{extra}
Inv == {inv}
====
""")
    with open(os.path.join(d, name + ".cfg"), "w") as f:
        f.write(f"INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK {deadlock}\n")


def alone(d, name, *options):
    r = subprocess.run([manyan, *options, name], cwd=d, capture_output=True, text=True, timeout=300)
    return r.returncode, r.stdout


def partitioned(d, name, n, *options, joins=None, kill_after=None):
    port = free_port()
    c = subprocess.Popen([manyan, "-coordinator", str(port), "-partitions", str(n), *options, name], cwd=d,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    join = [manyan, "-join", f"127.0.0.1:{port}"]
    ws = [subprocess.Popen(join + extra, cwd=d, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
          for extra in (joins or [[]] * n)]
    try:
        if kill_after:
            time.sleep(kill_after)
            ws[0].kill()
        out, err = c.communicate(timeout=300)
        for w in ws:
            w.wait(timeout=60)
    finally:
        for p in [c, *ws]:
            if p.poll() is None:
                p.kill()
    out = re.sub(r"^Trace exploration spec path: .*\n", "", out, flags=re.M)   # named by the time
    return c.returncode, out, err


def counts(out):
    return re.findall(r"^\d+ states generated, .*|^The depth of .*", out, re.M)


def trace(out):
    return len(re.findall(r"^State \d+:", out, re.M))


def held(err):
    return [int(x) for x in re.findall(r"partition \d+ of \d+ held (\d+) states", err)]


with tempfile.TemporaryDirectory() as d:
    model(d, "Full", "a + b + c < 1000")
    status, out = alone(d, "Full")
    check(status == 0 and "32768 distinct" in out, out)
    for n in (1, 2, 3, 4):
        s, o, e = partitioned(d, "Full", n)
        check(s == 0 and counts(o) == counts(out), f"{n} partitions: {s}\n{o}{e}")
        check(sum(held(e)) == 32768 and len(held(e)) == n and "coordinator held 1 states" in e, e)
        check(n == 1 or max(held(e)) < 32768 // n * 2, f"uneven: {held(e)}")
    s, o, e = partitioned(d, "Full", 3, joins=[["-workers", "3"]])
    check(s == 0 and counts(o) == counts(out), f"-workers 3: {s}\n{o}{e}")
    # a budget a third of the states: one partition is full, four are not
    s, o, e = partitioned(d, "Full", 1, "-fpmem", "262144")
    check(s == 123 and "partition 1 of 1 is full" in e and "No error" not in o, f"full: {s}\n{o}{e}")
    s, o, e = partitioned(d, "Full", 4, "-fpmem", "262144")
    check(s == 0 and counts(o) == counts(out), f"four in budget: {s}\n{o}{e}")
    # errors: the plain run's status and trace length, the same each run
    wrong = {
        "Invariant": dict(inv="a + b + c < 25"),
        "Assertion": dict(inv='Assert(a + b + c < 9, "too far")'),
        "Evaluation": dict(inv="a + b + c # 20 \\/ <<1>>[a + b] = 0"),
        "Deadlock": dict(inv="TRUE", deadlock="TRUE", top=8),
        "Strings": dict(inv='s # ToString(10)', extra='\n        \\/ a = 10 /\\ s = "start" /\\ s\' = ToString(a) /\\ UNCHANGED <<a, b, c>>'),
    }
    for name, m in wrong.items():
        model(d, name, **m)
        status, out = alone(d, name)
        s, o, e = partitioned(d, name, 3)
        check(status != 0 and s == status, f"{name}: {s}, not {status}\n{o}{e}")
        check(trace(o) == trace(out) > 0, f"{name}: a trace of {trace(o)}, not {trace(out)}\n{o}")
        again = partitioned(d, name, 3)[1]
        check(again == o, f"{name}: another run differs:\n" + "".join(difflib.unified_diff(o.splitlines(True), again.splitlines(True))))
    # a lost partition takes its states with it
    model(d, "Big", "a + b + c < 1000000", top=200)
    s, o, e = partitioned(d, "Big", 2, kill_after=3)
    check(s == 255 and "is lost" in e, f"lost partition: {s}\n{e}")
    r = subprocess.run([manyan, "-partitions", "2", "Full"], cwd=d, capture_output=True, text=True)
    check(r.returncode == 255 and "without -coordinator" in r.stderr, r.stderr)
print("partitions.py: passed")
