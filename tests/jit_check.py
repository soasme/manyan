"""-jit-check must find a difference between the generated code and the interpreter.

usage: jit_check.py ENGINE

Each case runs a small spec with -jit-check. Without a fault it finds no
difference, having compared the code's runs (MANYAN_LAYOUT_STATS counts
them). With one, planted in the C of an action, a guard or an invariant by
a compiler that edits the source first (MANYAN_JIT_CC), as a fault of the
code generator would be, it stops with exit 255 and names the action, what
differs, both results and the state. A case whose edit changes nothing
fails: the text it edits is not what the generator writes any more.
Exit 1 if a case fails.
"""
import os
import re
import shlex
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

DIGITS = """---- MODULE digits ----
EXTENDS Naturals
CONSTANTS N, B
VARIABLE d
Init == d = [i \\in 1..N |-> 0]
Next == \\E i \\in 1..N : d' = [d EXCEPT ![i] = (@ + 1) % B] \\/ d' = [d EXCEPT ![i] = (@ + B - 1) % B]
Digits == d \\in [1..N -> 0..B-1]
====
CONSTANTS N = 3 B = 3
INIT Init
NEXT Next
INVARIANT Digits
"""

QUEUE = """---- MODULE queue ----
EXTENDS Naturals, Sequences
CONSTANTS Msgs, Cap
VARIABLES q, sent, got
Init == q = <<>> /\\ sent = 0 /\\ got = 0
Send(m) == Len(q) < Cap /\\ q' = Append(q, [val |-> m, seq |-> sent % 4]) /\\ sent' = (sent + 1) % 8 /\\ UNCHANGED got
Recv == q # <<>> /\\ q' = Tail(q) /\\ got' = (got + Head(q).val) % 7 /\\ UNCHANGED sent
Next == (\\E m \\in Msgs : Send(m)) \\/ Recv
TypeOK == Len(q) <= Cap /\\ \\A i \\in 1..Len(q) : q[i].val \\in Msgs
====
CONSTANTS Msgs = {1, 2} Cap = 3
INIT Init
NEXT Next
INVARIANT TypeOK
"""

# name, spec, sed script on the generated C, what the report must say
CASES = [
    ("a lowered action's successor", DIGITS, r"s/^v = a % b;/v = (a + 1) % b;/",
     ["action: Next", "successor 1 of 1, variable d", "interpreter: <<1, 0, 0>>", "generated code: <<2, 0, 0>>", "d = <<0, 0, 0>>"]),
    ("an action's guard", QUEUE, r"s/I(t1) < INT64_C(3)/I(t1) < INT64_C(2)/",
     ["action: Send", "its guard", "interpreter: 1 successor", "generated code: 0 successors", "sent = 2"]),
    ("an invariant", QUEUE, r"s/BOOL(I(t1) <= INT64_C(3))/BOOL(I(t1) <= INT64_C(2))/",
     ["at: TypeOK", "interpreter: TRUE", "generated code: FALSE", "sent = 3"]),
]


def run(engine, directory, spec, sed=None):
    module = re.search(r"MODULE (\w+)", spec).group(1)
    text, _, cfg = spec.partition("\n====\n")
    (directory / f"{module}.tla").write_text(text + "\n====\n")
    (directory / f"{module}.cfg").write_text(cfg)
    env = dict(os.environ, MANYAN_LAYOUT_STATS="1")
    if sed:
        cc = directory / "cc.sh"
        planted = directory / "planted"
        cc.write_text(f"""#!/bin/sh
for src; do :; done
cp "$src" "$src.orig"
sed -i '{sed}' "$src"
cmp -s "$src" "$src.orig" || touch {planted}
exec cc "$@"
""")
        cc.chmod(cc.stat().st_mode | stat.S_IXUSR)
        env["MANYAN_JIT_CC"] = str(cc)
    p = subprocess.run([*engine, "-jit-check", "-workers", "1", "-config", f"{module}.cfg", module],
                       cwd=directory, capture_output=True, text=True, timeout=300, env=env)
    return p, sed is None or (directory / "planted").exists()


def failures(engine):
    problems = []
    for name, spec, sed, says in CASES:
        with tempfile.TemporaryDirectory() as d:
            p, _ = run(engine, Path(d), spec)
            m = re.search(r"no difference: (\d+) lowered actions and (\d+) runs", p.stderr)
            if p.returncode != 0 or not m or int(m[1]) + int(m[2]) == 0:
                problems.append(f"{name}: without a fault, exit {p.returncode}, {p.stderr[-300:]!r}")
        with tempfile.TemporaryDirectory() as d:
            p, planted = run(engine, Path(d), spec, sed)
            if not planted:
                problems.append(f"{name}: the edit {sed} changed none of the generated C")
            elif p.returncode != 255 or "-jit-check: the generated code and the interpreter differ" not in p.stderr:
                problems.append(f"{name}: with a fault, exit {p.returncode}, not 255 and the report: {p.stderr[-300:]!r}")
            else:
                problems += [f"{name}: the report lacks {s!r}: {p.stderr}" for s in says if s not in p.stderr]
    return problems


def main():
    engine = shlex.split(sys.argv[1])
    engine[0] = os.path.abspath(engine[0])
    problems = failures(engine)
    for problem in problems: print("FAIL", problem)
    print(f"jit_check: {len(CASES)} cases, {len(problems)} failed")
    sys.exit(1 if problems else 0)


main()
