#!/usr/bin/env python3
"""An output Manyan cannot write, as on a full disk, is said to be so, and a
check that loses one does not end as successful. Every write to a file fails
here (ulimit -f 0), what it prints going to a pipe; then what it prints is
lost (/dev/full).

Usage: full_disk.py MANYAN
"""

import os
import resource
import signal
import subprocess
import sys
import tempfile
import tmpdirs  # noqa: E402,F401  (#1744)

# A module whose check writes: each output's operator or option, and whether
# the invariant holds.
MODULE = """---- MODULE M ----
EXTENDS Naturals, TLC, Json, CSV, IOUtils
VARIABLE
  \\* @type: Int;
  x
Init == x = 0 /\\ {init}
Next == x < 2 /\\ x' = x + 1
Spec == Init /\\ [][Next]_x
Inv == x < {bound}
====
"""

# CommunityModules' operators that Manyan builds in.
STUBS = {"CSV": "CSVWrite(template, val, file) == TRUE", "IOUtils": "IOSerialize(val, file, compress) == TRUE"}

# The file written, the operator in Init that writes it, the options, and
# the invariant's bound: 3 holds, 2 is violated.
CASES = [
    ("user.txt", 'PrintT("x")', ["-userFile", "user.txt"], 3),
    ("result.json", "TRUE", ["-result", "result.json"], 3),
    ("graph.dot", "TRUE", ["-dump", "dot", "graph"], 3),
    ("graph.dump", "TRUE", ["-dump", "graph"], 3),
    ("out.json", "TRUE", ["-dumpTrace", "json", "out.json"], 2),
    ("out.tla", "TRUE", ["-dumpTrace", "tla", "out.tla"], 2),
    ("_TTrace_", "TRUE", [], 2),
    ("sim_0_0", "TRUE", ["-simulate", "num=1,file=sim", "-seed", "1"], 3),
    ("M_actions.dot", "TRUE", ["-simulate", "num=1,stats=basic", "-seed", "1"], 3),
    ("violation.itf.json", "TRUE", ["-symbolic", "-length", "3", "-run-dir", "."], 2),
    ("violation.itf.json", "TRUE", ["-run-dir", "."], 2),
    ("report.json", "TRUE", ["-validateTrace", "trace.ndjson", "-validateReport", "report.json"], 3),
    ("o.json", 'JsonSerialize("o.json", <<1>>)', ["-allow-io"], 3),
    ("o.ndjson", 'ndJsonSerialize("o.ndjson", <<[a |-> 1]>>)', ["-allow-io"], 3),
    ("o.csv", 'CSVWrite("%1$s", <<1>>, "o.csv")', ["-allow-io"], 3),
    ("o.bin", 'IOSerialize(<<1>>, "o.bin", FALSE)', ["-allow-io"], 3),
]


def fail_writes():
    signal.signal(signal.SIGXFSZ, signal.SIG_IGN)   # the write fails instead
    resource.setrlimit(resource.RLIMIT_FSIZE, (0, 0))


def write_model(d, init, bound):
    for file, text in [("M.tla", MODULE.format(init=init, bound=bound)),
                       ("M.cfg", "SPECIFICATION Spec\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"),
                       *((f"{m}.tla", f"---- MODULE {m} ----\n{op}\n====\n") for m, op in STUBS.items()),
                       ("trace.ndjson", '{"x":0}\n{"x":1}\n')]:
        with open(os.path.join(d, file), "w") as f:
            f.write(text)


def check(manyan, name, init, options, bound, full):
    with tempfile.TemporaryDirectory() as d:
        write_model(d, init, bound)
        te = [] if name == "_TTrace_" else ["-noGenerateSpecTE"]
        run = subprocess.run([manyan, *options, *te, "M.tla"], cwd=d, text=True, capture_output=True,
                             timeout=60, preexec_fn=fail_writes if full else None)
        written = [f for f in os.listdir(d) if name in f and os.path.getsize(os.path.join(d, f))]
        return run.returncode, run.stdout + run.stderr, written


# Standard output lost: a check, one that finds a violation, -fmt, -version.
# The options, the invariant's bound and the status with it written.
STDOUT = [(["M.tla"], 3, 0), (["M.tla"], 2, 12), (["-fmt", "M.tla"], 3, 0), (["-version"], 3, 0)]


def check_stdout(manyan, options, bound, status):
    with tempfile.TemporaryDirectory() as d:
        write_model(d, "TRUE", bound)
        full = os.path.exists("/dev/full")   # Linux's; elsewhere a file under the limit
        with open("/dev/full" if full else os.path.join(d, "stdout"), "w") as out:
            run = subprocess.run([manyan, *options], cwd=d, text=True, stdout=out, stderr=subprocess.PIPE,
                                 timeout=60, preexec_fn=None if full else fail_writes)
    if run.returncode == (status or 1) and "manyan: writing standard output" in run.stderr:
        return 0
    print(f"FAIL stdout {options} {bound}: exit {run.returncode}\n{run.stderr[-600:]}")
    return 1


def main():
    manyan = os.path.abspath(sys.argv[1])
    failed = 0
    for name, init, options, bound in CASES:
        status, out, written = check(manyan, name, init, options, bound, False)
        if not written:
            failed += 1
            print(f"FAIL {name}: not written at all (exit {status})\n{out}")
            continue
        full_status, out, _ = check(manyan, name, init, options, bound, True)
        said = any(name in line and ("annot write" in line or "rror" in line or "File too large" in line or "Failed" in line or "Exception" in line)
                   for line in out.splitlines())
        # TLC's -dumpTrace tla writes by Serialize, whose failure the postcondition reports.
        said = said or f"produced the following error:\n{name}" in out   # CSVWrite's, as TLC's
        said = said or name == "out.tla" and "Postcondition _TLAPlusCounterExample" in out
        # A violation keeps its status; a check that found none fails.
        kept = full_status == status if status else full_status != 0
        if not (said and kept):
            failed += 1
            print(f"FAIL {name}: exit {status} -> {full_status}, {'said' if said else 'not said'}\n{out[-600:]}")
    failed += sum(check_stdout(manyan, *case) for case in STDOUT)
    total = len(CASES) + len(STDOUT)
    print(f"full disk                  {total - failed}/{total}")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
