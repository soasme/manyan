"""Lowered code against the engine, on random models.

usage: lower_diff.py ENGINE [--runs N] [--seed S] [--keep DIR]

Each model has variables of small integer ranges, constants, operators
called with constant arguments, IF and CASE whose guards are constant or
not, CHOOSE over constant sets (some empty: an error), LET and RECURSIVE
operators, and checks (an invariant, a constraint, an action property)
that may fail on a state, by Assert or an empty CHOOSE. ENGINE checks it
three times: as it is; with MANYAN_LAYOUT=compare, which expands each state
both ways and counts the steps whose successors differ; and with
MANYAN_LAYOUT=lower, whose checks run as lowered. The reports must be the
same, and no step differ. Exit 1 if one does.
"""
import argparse
import os
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

M = 7   # each variable's values: 0 .. M - 1


class Gen:
    def __init__(self, rng):
        self.r = rng

    def const(self, depth):   # an integer expression of constants alone
        r = self.r
        k = r.randrange(6 if depth else 3)
        if k == 0: return str(r.randrange(5))
        if k == 1: return "N"
        if k == 2: return f"Evens({self.const(depth - 1) if depth else 'N'})"
        if k == 3: return f"Sum({self.cset(depth - 1)})"
        if k == 4: return f"(CHOOSE m \\in {self.cset(depth - 1)} : m > {r.randrange(4)})"
        return f"IF {self.cbool(depth - 1)} THEN {self.const(depth - 1)} ELSE {self.const(depth - 1)}"

    def cset(self, depth):   # a constant set of integers
        r = self.r
        k = r.randrange(4 if depth > 0 else 2)
        if k == 0: return f"1 .. {r.randrange(5)}"
        if k == 1: return "Small"
        if k == 2: return f"{{i \\in Small : i % 2 = {r.randrange(2)}}}"
        return f"({self.cset(depth - 1)} \\ {{{self.const(depth - 1)}}})"

    def cbool(self, depth):
        r = self.r
        return f"{self.const(max(depth, 0))} {r.choice(['<', '=', '>', '#'])} {r.randrange(5)}"

    def val(self, depth, vars):   # an integer expression of the state and constants
        r = self.r
        k = r.randrange(6 if depth else 2)
        if k == 0: return r.choice(vars)
        if k == 1: return self.const(1)
        if k == 2: return f"({self.val(depth - 1, vars)} + {self.val(depth - 1, vars)})"
        if k == 3:
            g = self.cbool(1) if r.random() < 0.6 else f"{r.choice(vars)} < {r.randrange(M)}"
            return f"(IF {g} THEN {self.val(depth - 1, vars)} ELSE {self.val(depth - 1, vars)})"
        if k == 4:
            arms = " [] ".join(f"{self.cbool(1) if r.random() < 0.5 else r.choice(vars) + ' = ' + str(r.randrange(M))} -> {self.val(depth - 1, vars)}"
                               for _ in range(r.randrange(1, 3)))
            return f"(CASE {arms} [] OTHER -> {self.val(depth - 1, vars)})"
        return f"(LET z == {self.const(1)} IN z + {self.val(depth - 1, vars)})"

    def model(self, name):
        r = self.r
        vars = ["x", "y"][: r.randrange(1, 3)]
        assigns = []
        for v in vars:
            e = self.val(3, vars + ["k"])
            if r.random() < 0.15:   # an error behind a guard, the state's
                e = f"IF {v} < {r.randrange(2, M)} THEN {e} ELSE (CHOOSE m \\in {{}} : TRUE)"
            assigns.append(f"{v}' = ({e}) % {M}")
        nxt = " /\\ ".join(assigns)
        cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n"
        check = ""
        if r.random() < 0.4:   # a check that may fail: the engine's report, lowered or not
            v, c = r.choice(vars), r.randrange(M)
            kind = r.choice(["INVARIANT", "CONSTRAINT", "PROPERTY"])
            w = v + "'" if kind == "PROPERTY" else v
            body = r.choice([f'Assert({w} # {c}, "boom")', f"({w} = {c} => (CHOOSE m \\in {{}} : TRUE) = 0)",
                             f'{w} < {M} /\\ ({w} = {c} => Assert(FALSE, "boom"))'])
            check = f"Check == [][{body}]_<<{', '.join(vars)}>>\n" if kind == "PROPERTY" else f"Check == {body}\n"
            cfg += f"{kind} Check\n"
        return cfg, f"""---- MODULE {name} ----
EXTENDS Integers, FiniteSets, TLC
VARIABLES {', '.join(vars)}
N == {r.randrange(1, 5)}
Small == {{{', '.join(str(i) for i in sorted(r.sample(range(6), r.randrange(0, 5))))}}}
Evens(a) == Cardinality({{i \\in 1 .. a : i % 2 = 0}})
RECURSIVE Sum(_)
Sum(S) == IF S = {{}} THEN 0 ELSE LET c == CHOOSE m \\in S : TRUE IN c + Sum(S \\ {{c}})
Init == {' /\\ '.join(f'{v} = {r.randrange(M)}' for v in vars)}
Next == \\E k \\in 1 .. 2 : {nxt}
TypeOK == {' /\\ '.join(f'{v} \\in 0 .. {M - 1}' for v in vars)}
{check}====
"""


def report(out):   # the trace's file is named by the second it was written
    return "\n".join(re.sub(r"_TTrace_\d+", "_TTrace", l) for l in out.splitlines()
                     if not re.search(r"seconds|^Starting|^Finished|^layout |^manyan version|^Running|fingerprint|^  ", l))


def main():
    p = argparse.ArgumentParser()
    p.add_argument("engine")
    p.add_argument("--runs", type=int, default=100)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--keep")
    a = p.parse_args()
    engine = a.engine.split()
    engine[0] = str(Path(engine[0]).resolve())
    rng = random.Random(a.seed)
    bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(a.keep or tmp)
        d.mkdir(parents=True, exist_ok=True)
        for i in range(a.runs):
            name = f"L{i}"
            cfg, tla = Gen(rng).model(name)
            (d / f"{name}.tla").write_text(tla)
            (d / f"{name}.cfg").write_text(cfg)
            cmd = engine + ["-workers", "1", f"{name}.tla"]
            plain = subprocess.run(cmd, cwd=d, capture_output=True, text=True, timeout=120)
            env = dict(os.environ, MANYAN_LAYOUT="compare", MANYAN_LAYOUT_STATS="1")
            low = subprocess.run(cmd, cwd=d, capture_output=True, text=True, timeout=120, env=env)
            lowered = subprocess.run(cmd, cwd=d, capture_output=True, text=True, timeout=120, env=dict(os.environ, MANYAN_LAYOUT="lower"))
            both = low.stdout + low.stderr
            differ = re.search(r"layout compare: \d+ actions compared, (\d+) differ", both)
            why = ("reports differ" if report(plain.stdout) != report(low.stdout) or plain.returncode != low.returncode
                   else "reports differ, lowered" if report(plain.stdout) != report(lowered.stdout) or plain.returncode != lowered.returncode
                   else "steps differ" if differ and differ.group(1) != "0" else
                   "a successor count differs" if "successors lowered" in both else None)
            if why:
                bad += 1
                print(f"FAIL {name} (seed {a.seed}): {why}")
                print((d / f"{name}.tla").read_text())
                if not a.keep: (Path.cwd() / f"lower_diff_{a.seed}_{name}.tla").write_text((d / f"{name}.tla").read_text())
    print(f"{a.runs - bad}/{a.runs} models agree")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
