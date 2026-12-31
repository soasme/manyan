"""-partitions: workers that keep the states, one partition each.

usage: partitions.py MANYAN

Each model is checked alone and with a coordinator and its partitions on
this machine: the exit status, the counts of a complete run, the length of
a trace, and what each side held.
"""
import difflib
import os
import re
import signal
import socket
import subprocess
import sys
import tempfile
import time
import tmpdirs  # noqa: E402,F401  (#1744)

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


def partitioned(d, name, n, *options, joins=None, kill=False, env=None, stall=False):
    for tries in range(5):
        port = free_port()   # which another may take before the coordinator does
        c = subprocess.Popen([manyan, "-coordinator", str(port), "-partitions", str(n), *options, name], cwd=d,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)
        join = [manyan, "-join", f"127.0.0.1:{port}"]
        ws = [subprocess.Popen(join + extra, cwd=d, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=env)
              for extra in (joins or [[]] * n)]
        if stall:   # one more, which stops itself before it ends its first level
            ws.append(subprocess.Popen(join, cwd=d, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                       env={**os.environ, "MANYAN_STALL_LINK": "1"}))
        try:
            said = ""
            if kill:   # once the partitions are set, and the check well under way
                for line in c.stderr:
                    said += line
                    if "partitions are set" in line:
                        time.sleep(1)
                        ws[0].kill()
                        break
            out, err = c.communicate(timeout=300)
            err = said + err
            if "cannot listen" not in err:
                if stall:   # the others end with the coordinator; then it goes on, to find the same
                    for w in ws[:-1]:
                        w.wait(timeout=30)
                    ws[-1].send_signal(signal.SIGCONT)
                for w in ws:
                    w.wait(timeout=60)
                if stall:
                    check([w.returncode for w in ws] == [c.returncode] * len(ws), f"{name}: the workers' exits {[w.returncode for w in ws]}")
                if c.returncode == 0:   # none takes another's leaving for a loss
                    check([w.returncode for w in ws] == [0] * len(ws), f"{name}: the workers' exits {[w.returncode for w in ws]}")
                break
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


def estimates(out):
    return re.findall(r"^  (?:calculated|based on).*", out, re.M)


def held(err):
    return [int(x) for x in re.findall(r"partition \d+ of \d+ held (\d+) states", err)]


with tempfile.TemporaryDirectory() as d:
    model(d, "Full", "a + b + c < 1000")
    status, out = alone(d, "Full")
    check(status == 0 and "32768 distinct" in out, out)
    check(len(estimates(out)) == 2, out)   # the closest two fingerprints too (#1661)
    for n in (1, 2, 3, 4):
        s, o, e = partitioned(d, "Full", n)
        check(s == 0 and counts(o) == counts(out), f"{n} partitions: {s}\n{o}{e}")
        # the closest two are in different partitions for some n, which are no ranges of fp
        check(estimates(o) == estimates(out), f"{n} partitions: {estimates(o)}, not {estimates(out)}")
        check(sum(held(e)) == 32768 and len(held(e)) == n and "coordinator held 1 states" in e, e)
        check(n == 1 or max(held(e)) < 32768 // n * 2, f"uneven: {held(e)}")
    s, o, e = partitioned(d, "Full", 3, joins=[["-workers", "3"]])
    check(s == 0 and counts(o) == counts(out), f"-workers 3: {s}\n{o}{e}")
    # a budget a third of the states: one partition is full, four are not
    s, o, e = partitioned(d, "Full", 1, "-fpmem", "262144")
    check(s == 123 and "partition 1 of 1 is full" in e and "No error" not in o, f"full: {s}\n{o}{e}")
    s, o, e = partitioned(d, "Full", 4, "-fpmem", "262144")
    check(s == 0 and counts(o) == counts(out), f"four in budget: {s}\n{o}{e}")
    # stopped by -timeout: the partitions' states are counted, as of the last level (#1670)
    model(d, "Big", "TRUE", top=200)
    s, o, e = partitioned(d, "Big", 2, "-timeout", "3")
    found = re.search(r"(\d+) distinct states found, (\d+) states left on queue", o)
    check(s != 0 and "ran out of time" in o and found, f"-timeout: {s}\n{o}{e}")
    check(int(found[1]) > 1000 and int(found[2]) < int(found[1]), f"-timeout counts {found[0]}")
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
    # what Next prints is printed as often as alone: not again as the
    # coordinator expands a behavior's states anew (#1680)
    with open(os.path.join(d, "Printed.tla"), "w") as f:   # one state a level, so no more are expanded than alone
        f.write('---- MODULE Printed ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n'
                'Next == PrintT(<<"expand", x>>) /\\ x < 6 /\\ x\' = x + 1\nInv == x # 3\n====\n')
    with open(os.path.join(d, "Printed.cfg"), "w") as f:
        f.write("INIT Init\nNEXT Next\nINVARIANT Inv\n")
    status, out = alone(d, "Printed")
    s, o, e = partitioned(d, "Printed", 2)
    printed = lambda out: len(re.findall(r'^<<"expand"', out, re.M))
    check(s == status == 12 and printed(o) == printed(out) > 0, f"Printed: {printed(o)} lines printed, not {printed(out)}\n{o}")
    # a step's warnings are printed as one process prints them, each once and
    # where it was made among what Print printed (#1950): a repeated first
    # one, one made once, and one of a state the search expands itself
    with open(os.path.join(d, "Warns.tla"), "w") as f:
        f.write("""---- MODULE Warns ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == /\\ x < 6
        /\\ PrintT(<<"expand", x>>)
        /\\ x' = x + 1 + Len([<<>> EXCEPT ![1] = x])
        /\\ x = 3 => [<<>> EXCEPT ![2] = x] = <<>>
        /\\ PrintT(<<"expanded", x>>)
        /\\ x = 4 => TLCGet("duration") >= 0
Inv == x # 7
====
""")
    with open(os.path.join(d, "Warns.cfg"), "w") as f:
        f.write("INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n")
    said = lambda out: out.partition("generated.\n")[2].partition("Model checking completed")[0]
    for options in (), ("-nowarning",):
        status, out = alone(d, "Warns", *options)
        s, o, e = partitioned(d, "Warns", 2, *options)
        check(s == status == 0 and said(o) == said(out), f"Warns {options}: {s}\n{o}\nalone:\n{out}")
        check(out.count("Warning:") == (0 if options else 3), out)
    # and such states are not given back, to be expanded by the search one at a
    # time, each after its behavior: tens of times slower
    with open(os.path.join(d, "Deep.tla"), "w") as f:
        f.write("""---- MODULE Deep ----
EXTENDS Naturals, Sequences
VARIABLES x, k
Init == x \\in 1..100 /\\ k = 0
Next == k < 80 /\\ k' = k + 1 /\\ x' = x + Len([<<>> EXCEPT ![1] = x])
====
""")
    with open(os.path.join(d, "Deep.cfg"), "w") as f:
        f.write("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n")
    took = {}
    for options in ("-nowarning",), ():
        began = time.monotonic()
        s, o, e = partitioned(d, "Deep", 2, *options)
        took[options] = time.monotonic() - began
        check(s == 0 and "8100 distinct" in o and o.count("Warning:") == (0 if options else 2), f"Deep: {s}\n{o}{e}")
    check(took[()] < 5 * took[("-nowarning",)] + 1, f"Deep: {took[()]:.1f} s with warnings, {took[('-nowarning',)]:.1f} s without")
    # a state the search expands itself, of those deeper than found: the
    # behavior and depth are the partitions' (TLCGet("duration") is its own)
    for name, top, inv in ("Path", 24, "x # 25"), ("Depth", 18, "TRUE"):
        with open(os.path.join(d, name + ".tla"), "w") as f:
            f.write(f"""---- MODULE {name} ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == \\/ x = 0 /\\ x' \\in {{1, 11}}
        \\/ x \\in 1..8 /\\ x' = x + 1
        \\/ x = 9 /\\ TLCGet("duration") >= 0 /\\ x' = 15
        \\/ x \\in 11..{top} /\\ x' = x + 1
Inv == {inv}
====
""")
        with open(os.path.join(d, name + ".cfg"), "w") as f:
            f.write("INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n")
        status, out = alone(d, name)
        s, o, e = partitioned(d, name, 3)
        check(s == status and trace(o) == trace(out), f"{name}: {s}, a trace of {trace(o)}, not {trace(out)}\n{o}")
        check(s != 0 or counts(o) == counts(out), f"{name}: {counts(o)}, not {counts(out)}")
    # a behavior longer than what part_behavior first has room for
    model(d, "Long", "a + b + c < 150", top=70)
    status, out = alone(d, "Long")
    s, o, e = partitioned(d, "Long", 3)
    check(s == status == 12 and trace(o) == trace(out) == 151, f"Long: {s}, {trace(o)}, {trace(out)}\n{e}")
    # every state expanded by the search, its behavior through others so
    with open(os.path.join(d, "Own.tla"), "w") as f:
        f.write("---- MODULE Own ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n"
                "Next == TLCGet(\"duration\") >= 0 /\\ x < 8 /\\ x' = x + 1\nInv == x # 6\n====\n")
    with open(os.path.join(d, "Own.cfg"), "w") as f:
        f.write("INIT Init\nNEXT Next\nINVARIANT Inv\n")
    status, out = alone(d, "Own")
    s, o, e = partitioned(d, "Own", 2)
    check(s == status == 12 and trace(o) == trace(out) == 7, f"Own: {s}, {trace(o)}, {trace(out)}\n{e}")
    r = subprocess.run([manyan, "-coordinator", str(free_port()), "-partitions", "2", "-vacuity", "Full"],
                       cwd=d, capture_output=True, text=True, timeout=60)
    check(r.returncode == 255 and "with -vacuity" in r.stderr, r.stderr)
    # the partitions link to each other; MANYAN_PARTITION_RELAY has the coordinator pass the successors on
    relay = dict(os.environ, MANYAN_PARTITION_RELAY="1")
    for name in ("Full", "Invariant"):
        s, o, e = partitioned(d, name, 4)
        r, q, f = partitioned(d, name, 4, env=relay)
        check("linked to each other" in e and "coordinator passes" in f, e + f)
        check((s, counts(o), trace(o)) == (r, counts(q), trace(q)), f"{name}: linked {s} {counts(o)}, relayed {r} {counts(q)}")
    # under SYMMETRY, the counts of one process, and the same trace each run, linked or relayed
    for name, inv in ("Sym", "TRUE"), ("SymBad", "~ \\E p, q \\in P : p # q /\\ pc[p] = 4 /\\ pc[q] = 4 /\\ last = p"):
        with open(os.path.join(d, name + ".tla"), "w") as f:
            f.write(f"""---- MODULE {name} ----
EXTENDS Naturals, TLC
CONSTANTS P, none
VARIABLES pc, last
Init == pc = [p \\in P |-> 0] /\\ last = none
Next == \\E p \\in P : pc[p] < 4 /\\ pc' = [pc EXCEPT ![p] = @ + 1] /\\ last' = p
Sym == Permutations(P)
Inv == {inv}
====
""")
        with open(os.path.join(d, name + ".cfg"), "w") as f:
            f.write("CONSTANTS P = {p1, p2, p3, p4}\n none = none\nINIT Init\nNEXT Next\nSYMMETRY Sym\n"
                    "INVARIANT Inv\nCHECK_DEADLOCK FALSE\n")
        status, out = alone(d, name)
        runs = [partitioned(d, name, 4, env=env) for env in (None, None, None, relay, relay)]
        for s, o, e in runs:
            check(s == status and trace(o) == trace(out), f"{name}: {s}, a trace of {trace(o)}, not {trace(out)}\n{o}{e}")
            check(status or counts(o) == counts(out), f"{name}: {counts(o)}, not {counts(out)}")
            # the least of a state's permutations is mostly small, yet each partition gets its share (#1679)
            check(status or max(held(e)) < sum(held(e)) // 4 * 2, f"{name}: uneven: {held(e)}")
        check(len({o for s, o, e in runs}) == 1, f"{name}: runs differ\n" + "".join(sorted({o for s, o, e in runs})))
    # a step property that only a step back to a state already found violates
    with open(os.path.join(d, "Step.tla"), "w") as f:
        f.write("---- MODULE Step ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n"
                "Next == (x < 40 /\\ x' = x + 1) \\/ (x = 30 /\\ x' = 5)\nUp == [][x' > x]_x\nSmall == [](x < 100)\n====\n")
    with open(os.path.join(d, "Step.cfg"), "w") as f:
        f.write("INIT Init\nNEXT Next\nPROPERTIES Up Small\nCHECK_DEADLOCK FALSE\n")
    status, out = alone(d, "Step")
    s, o, e = partitioned(d, "Step", 4)
    check(s == status != 0 and trace(o) == trace(out), f"Step: {s}, a trace of {trace(o)}, not {status}, {trace(out)}\n{o}{e}")
    # a lost partition takes its states with it
    model(d, "Big", "a + b + c < 1000000", top=200)
    s, o, e = partitioned(d, "Big", 2, kill=True)
    check(s == 255 and "is lost" in e, f"lost partition: {s}\n{e}")
    # a partition that hangs: the one waiting for it ends too (#1746)
    if hasattr(signal, "SIGCONT"):
        s, o, e = partitioned(d, "Full", 2, joins=[[]], stall=True)
        check(s == 255 and "is lost" in e, f"hung partition: {s}\n{e}")
    for mode in ([], ["-simulate", "num=1", "-depth", "3"], ["-symbolic"]):   # #1747
        r = subprocess.run([manyan, "-partitions", "2", *mode, "Full"], cwd=d, capture_output=True, text=True)
        check(r.returncode == 255 and "without -coordinator" in r.stderr, f"{mode}: {r.returncode} {r.stderr}")
print("partitions.py: passed")
