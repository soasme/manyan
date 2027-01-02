"""-jit's memory: what the engine uses, and the engine's counts.

usage: jit_memory.py ENGINE

Each case runs a small spec with the engine and with -jit (every action and
invariant lowered, its build waited for), and -jit must end with the
engine's counts:

* 8 symmetric values, in a small address space (`ulimit -v`). The tables of
  hashes by a value's bits are permutations x 2^bits words for a layout
  (40320 permutations; a function of 4 of the values is 14 bits): gigabytes,
  reserved when made. Those layouts are walked where their table does not fit.
* A history of records, each state holding one, under SYMMETRY, with an
  invariant lowered code evaluates by the engine. -jit's peak resident
  memory must stay within 3 times the engine's; interning a state's history
  and its parts, each kept twice whole, took 30 times, and with a table of the
  results of the evaluations and a table of the successors outside the model, 3.7.

Exit 1 if a case fails.
"""
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

SYM8 = ("""---- MODULE sym8 ----
EXTENDS Naturals, TLC
CONSTANT S
VARIABLE f
Init == f = [i \\in 1..4 |-> CHOOSE s \\in S : TRUE]
Next == \\E i \\in 1..4, s \\in S : f' = [f EXCEPT ![i] = s]
TypeOK == f \\in [1..4 -> S]
Sym == Permutations(S)
====
""", "CONSTANT S = {a1, a2, a3, a4, a5, a6, a7, a8}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nSYMMETRY Sym\n")

HISTORY = ("""---- MODULE history ----
EXTENDS Naturals, Sequences, TLC
CONSTANTS Obj, Val, Hmax
VARIABLE h
Init == h = <<>>
Next == \\E o \\in Obj, v \\in Val, k \\in {"r", "w"} : h' = Append(h, [op |-> k, obj |-> o, val |-> v])
TypeOK == h \\in Seq([op : {"r", "w"}, obj : Obj, val : Val])
Wr(o) == {h[i] : i \\in DOMAIN h} \\cap {e \\in [op : {"w"}, obj : {o}, val : Val] : TRUE}
Writes == \\A o \\in Obj : Wr(o) \\subseteq {e \\in {h[i] : i \\in DOMAIN h} : e.op = "w"}
Sym == Permutations(Obj) \\cup Permutations(Val)
Bound == Len(h) <= Hmax
====
""", "CONSTANTS Obj = {x, y, z} Val = {V0, V1, V2} Hmax = 5\nINIT Init\nNEXT Next\nCONSTRAINT Bound\nINVARIANT TypeOK Writes\nSYMMETRY Sym\n")

COUNTS = re.compile(r"^\d+ states generated, \d+ distinct states found, \d+ states left on queue\.$", re.M)


def run(cmd, cwd, env=None):
    """The exit status, the counts, the end of the output and the peak resident kB of a run."""
    with tempfile.TemporaryFile("w+") as out:
        p = subprocess.Popen(cmd, cwd=cwd, stdout=out, stderr=subprocess.STDOUT, env=dict(os.environ, **(env or {})))
        _, status, usage = os.wait4(p.pid, 0)
        out.seek(0)
        text = out.read()
    return os.waitstatus_to_exitcode(status), COUNTS.findall(text), text, usage.ru_maxrss


def case(engine, spec, limit):
    """None if -jit, in the limit, found the engine's counts; else what went wrong."""
    module = re.search(r"MODULE (\w+)", spec[0]).group(1)
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / f"{module}.tla").write_text(spec[0])
        (Path(d) / f"{module}.cfg").write_text(spec[1])
        args = ["-workers", "1", "-config", f"{module}.cfg", f"{module}.tla"]
        want = run([engine, *args], d)
        got = run(["sh", "-c", f'ulimit -v {limit}; exec "$@"', "sh", engine, "-jit", *args], d,
                  {"MANYAN_JIT_AFTER": "0", "MANYAN_COMP_WAIT": "1", "MANYAN_LAYOUT_STATS": "1"})
    for what, (code, counts, text, _) in (("engine", want), ("-jit", got)):
        if code != 0 or len(counts) != 1:
            return f"{what}: exit {code}, {counts}: {text[-300:]!r}"
    if got[1] != want[1]:
        return f"-jit found {got[1]}, the engine {want[1]}"
    if "lowered and compiled" not in got[2]:
        return "-jit ran no lowered code"
    if got[3] > 3 * want[3]:
        return f"-jit peaked at {got[3] // 1024} MB, the engine at {want[3] // 1024} MB"
    return None


def main():
    if sys.platform != "linux":
        print("jit_memory: skipped, it needs ulimit -v")
        return 0
    engine = os.path.abspath(sys.argv[1])
    bad = 0
    for name, spec, limit in (("8 symmetric values", SYM8, 2000000), ("a history of records", HISTORY, "unlimited")):
        why = case(engine, spec, limit)
        print(f"jit_memory: {name}: {why or 'ok'}")
        bad += bool(why)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
