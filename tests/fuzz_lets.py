"""Fuzz the names a LET, an operator's parameter and an instance bind.

usage: fuzz_lets.py ENGINE --tlc "TLC CMD" [--base ENGINE] [--runs N] [--seed S] [--jobs N] [--keep DIR]

Each model binds a value that reads the variables (a number, a set, a
function, or one TLC keeps lazy), and reads it, primed and not, in any
order: by its name, through a chain of names defined from one another,
an operator's argument, or an instance's substitution. It does so in
Init, before the variables are assigned and after, in Next, invariants,
constraints, properties, fairness, VIEW, ALIAS and ENABLED. By default,
and with -strict, -jit and -workers 4, the engine must find an error
where TLC does, with TLC's counts where there is none, and by default
print TLC's counterexample to a safety property. A LET's instance is
read in constraints, invariants and [][A]_v alone: TLC cannot handle one
in Init or Next, and checks another property that has one as a temporal
one. With --base, an older engine, a failure in a mode where it agrees
with TLC is called a regression, and how many models it fails tells how
sharp the models are.
"""
import argparse
import collections
import itertools
import random
import re
import shlex
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

MODES = [[], ["-strict"], ["-jit"], ["-workers", "4"]]

# A value of V, and a Boolean of it, F: $ is an index, K a number, <> a comparison, IN \in or \notin.
VALUES = [
    ("V + 1", "F <> K"), ("V", "F <> K"), ("Sum(V)", "F <> K"), ("Fun[2] + V", "F <> K"), ("Fun[V + 1]", "F <> K"), ("M!Now", "F <> K"),
    ("Level + V", "F <> K"), ("Fun", "F[$] <> K"), ("Lazy", "F[$] <> K"), ("Set(V)", "K IN F"),
    ("<<V, 1, V + 1>>", "F[$] <> K"), ("[k |-> V, g |-> [n \\in Nat |-> V]]", "F.g[$] <> K"),
    ("[n \\in 1..3 |-> n + V]", "F[$] <> K"), ("[n \\in Nat |-> n + V]", "F[$] <> K"),
    ("[n \\in Int |-> IF n = V THEN 1 ELSE 0]", "F[$] <> K"), ("<<[n \\in Nat |-> n * V], V>>", "F[1][$] <> K"),
    ("[n \\in 1..2 |-> [j \\in 1..2 |-> n * j + V]]", "F[1][2] <> K"),
    ("{n \\in 0..4 : n > V}", "K IN F"), ("{n \\in Nat : n > V}", "K IN F"), ("{n + V : n \\in 0..2}", "K IN F"),
    ("{n \\in 0..4 : n # V} \\cup {V}", "K IN F"), ("SUBSET {V, 1}", "{K} IN F"), ("{0, V} \\X {V, 1}", "<<K, 1>> IN F"),
    ("[1..2 -> {V, 1}]", "<<K, 1>> IN F"), ("[a : {V}, b : {0, 1}]", "[a |-> K, b |-> 1] IN F"),
]
OPERATORS = """Id(p) == p
Prime(p) == p'
PrimeId(p) == Prime(p)
PrimeLet(p) == LET h == p IN h'
PrimeLets(p) == LET h == p k == h IN LET l == k IN l'
RECURSIVE Sum(_)
Sum(n) == IF n < 1 THEN 0 ELSE n + Sum(n - 1)
Set(v) == {n \\in 0..4 : n > v}
Fun == [n \\in 1..3 |-> n + x]
Lazy == [n \\in Nat |-> n + x + y]
Level == TLCGet("level")
M == INSTANCE Bound WITH v <- x + 0
"""
INSTANCED = """---- MODULE Bound ----
EXTENDS Integers
VARIABLE v
Now == v
Then == v'
ThenLet == LET h == v IN h'
Next(a) == a' = a + 1
Step == Next(v)
====
"""


class Lets:
    def __init__(self, rng):
        self.rng, self.numbers, self.instances = rng, itertools.count(1), False

    def name(self, c):
        return c + str(next(self.numbers))

    def value(self, vs):
        text, use = self.rng.choice(VALUES)
        return text.replace("V", self.rng.choice(list(vs) + [f"({' + '.join(vs)})"])), use

    def of(self, use, x):
        rng = self.rng
        use = use.replace("$", rng.choice("12")).replace("<>", rng.choice(["=", "<", ">", "#"])).replace("K", rng.choice("0123"))
        return "(" + use.replace("IN", rng.choice(["\\in", "\\notin"])).replace("F", x) + ")"

    def read(self, f, primed):
        """The value of name f, or of f', written one of many ways."""
        h, k = self.name("h"), self.name("k")
        now = [f, f, f"Id({f})", f"(LET {h} == {f} IN {h})"]
        then = [f"{f}'", f"{f}'", f"Id({f})'", f"Id({f}')", f"Prime({f})", f"PrimeId({f})", f"PrimeLet({f})", f"PrimeLets({f})",
                f"(LET {h} == {f} IN {h}')", f"(LET {h} == {f} {k} == {h} IN {k}')", f"(LET {h} == {f} IN LET {k} == {h} IN {k}')",
                f"(LET {h}({k}) == {f} IN {h}(1)')"]
        if self.instances:
            now.append(f"(LET {h} == INSTANCE Bound WITH v <- {f} IN {h}!Now)")
            then += [f"(LET {h} == INSTANCE Bound WITH v <- {f} IN {h}!{d})" for d in ("Then", "ThenLet", "Now'")]
        return self.rng.choice(then if primed else now)

    def join(self, *xs):
        return xs[0] if len(xs) == 1 else f"({xs[0]} {self.rng.choice(['/\\', '/\\', '\\/', '=>'])} {self.join(*xs[1:])})"

    def let(self, action, vs="xy", depth=0):
        """A Boolean of a value bound, that primes it now and then where it is an action."""
        rng = self.rng
        value, use = self.value(vs)
        f, g, op, z, p = (self.name(c) for c in "fgozp")
        x = f
        a = lambda: self.of(use, self.read(x, action and rng.random() < .45))
        shape = rng.randrange(9)
        if shape == 0:
            return f"(LET {f} == {value} IN {self.join(a(), a())})"
        if shape == 1:
            x = g
            return f"(LET {f} == {value} IN LET {g} == {f} IN {self.join(a(), a(), self.of(use, f))})"
        if shape == 2:
            v = rng.choice(vs)
            text, use = rng.choice(VALUES)
            return f"(LET {op}({p}) == {text.replace('V', p)} {f} == {op}({v}) IN {self.join(a(), a())})"
        if shape == 3:
            x = p
            body = self.join(a(), a())
            x = f
            return f"(LET {f} == {value} {op}({p}) == {body} IN {self.join(f'{op}({f})', a())})"
        if shape == 4:
            return f"(\\A {z} \\in 0..1 : LET {f} == {value} IN {self.join(a(), a())})"
        if shape == 5:
            return f"(\\E {z} \\in 0..1 : LET {f} == {value} IN {self.join(a(), f'({z} = 1)', a())})"
        if shape == 6:
            return f"(LET {f} == {value} IN IF {a()} THEN {a()} ELSE {a()})"
        if shape == 7 and depth < 2:
            return f"(LET {f} == {value} IN {self.join(a(), self.let(action, vs, depth + 1), a())})"
        if action and rng.random() < .3:
            return rng.choice(["M!Step", "(M!Then > M!Now)", "(M!ThenLet # 1)", f"(LET {f} == M!Now IN {f}' > {f})"])
        return f"(LET {f} == {value} {g} == {self.of(use, f)} IN {self.join(g + rng.choice(['', chr(39)] if action else ['']), a(), g)})"

    def state(self):
        rng, let = self.rng, self.let
        e = let(False)
        if rng.random() < .6:
            return e
        value, use = self.value("xy")
        f = self.name("f")
        a = lambda primed=False: self.of(use, self.read(f, primed))
        enabled = f"(ENABLED (x' \\in 0..1 /\\ y' = x /\\ {a()} /\\ {a(True)}))"
        return rng.choice([
            f"({e} \\/ ENABLED (x' = 1 - x /\\ y' \\in 0..1 /\\ {let(True)}))", f"(ENABLED (x' \\in 0..1 /\\ y' = y /\\ {let(True)}) => {e})",
            f"(TLCSet(1, x) /\\ {e} /\\ TLCGet(1) = x)", f"(TLCGet(\"level\") > 0 /\\ {e})",
            f"(LET {f} == {value} IN {a()} \\/ {enabled} \\/ {a()})", f"(LET {f} == {value} IN {enabled} => {a()})"])

    def init(self):
        rng, let = self.rng, self.let
        (one, use), (two, use2) = self.value("x"), self.value("x")
        f, g = self.name("f"), self.name("g")
        a, b = (lambda: self.of(use, self.read(f, False))), (lambda: self.of(use2, g))
        lazy = rng.choice(["[n \\in Nat |-> n + x]", "[n \\in 1..3 |-> x]", "[n \\in Int |-> IF n = x THEN 1 ELSE 0]", "<<x, [n \\in Nat |-> x]>>[2]"])
        return rng.choice([
            "x \\in 0..2 /\\ y \\in 0..2", f"x \\in 0..2 /\\ {let(False, 'x')} /\\ y \\in 0..2",
            f"y = 0 /\\ ((x = 0 /\\ {let(False)}) \\/ (x \\in 1..2 /\\ {let(False)}))",
            f"LET {f} == {one} IN x \\in 0..2 /\\ {a()} /\\ y \\in 0..1 /\\ {a()}",
            f"LET {f} == {one} {g} == {two} IN x \\in 0..2 /\\ y \\in 0..2 /\\ {a()} /\\ ({b()} \\/ {a()})",
            f"LET {f} == {lazy} IN x \\in 0..2 /\\ y = {f}[1]",
            f"LET {f} == {lazy} IN (x = 0 /\\ y = {f}[1]) \\/ (x = 2 /\\ y = {f}[1]) \\/ (x = 1 /\\ y = {f}[2] + {f}[1])",
            f"LET {f} == {lazy} {g} == {f} IN x \\in {{2, 0}} /\\ y \\in {{{g}[1], {f}[2]}} /\\ {g}[1] >= {f}[1]",
            f"\\E i \\in 0..1 : LET {f} == [n \\in Nat |-> n + i] IN x = {f}[0] /\\ (y = {f}[1] \\/ y = x) /\\ {let(False)}"])

    def instanced(self, make):
        self.instances = True
        text = make()
        self.instances = False
        return text

    def model(self, name):
        rng, let, state = self.rng, self.let, self.state
        step = lambda: f"[][{self.instanced(lambda: let(True))}]_<<x, y>>"
        nxt = rng.choice([
            "x' = (x + 1) % 3 /\\ y' = (y + x) % 3", f"x' \\in 0..2 /\\ y' = (x + y) % 3 /\\ {let(True)}",
            f"(x' = (x + 1) % 3 /\\ y' = y /\\ {let(True)}) \\/ (y' = (y + 1) % 3 /\\ x' = x)",
            f"{let(False)} /\\ x' = 1 - (x % 2) /\\ y' \\in 0..2 /\\ {let(True)}"])
        fair = rng.choice(["", " /\\ WF_<<x, y>>(Next)", f" /\\ WF_<<x, y>>(Next /\\ {let(True)})"])
        prop = rng.choice([
            lambda: f"[]{state()}", step, step, lambda: f"[]<>{let(False)}",
            lambda: f"{let(False)} ~> {let(False)}", lambda: f"[]<><<{let(True)}>>_<<x, y>>", lambda: f"<>[][{let(True)}]_x", lambda: let(False)])
        defs, cfg = [], ["SPECIFICATION Spec", "CHECK_DEADLOCK FALSE"]
        for keyword, d, chance, e in [
                ("INVARIANT", "Inv", .4, lambda: self.instanced(state)), ("CONSTRAINT", "Con", .25, lambda: self.instanced(state)),
                ("ACTION_CONSTRAINT", "Act", .25, lambda: self.instanced(lambda: let(True))),
                ("PROPERTY", "Prop", .5, prop), ("VIEW", "Vw", .15, lambda: "<<LET f == [n \\in Nat |-> n + x] IN f[1], x, y>>"),
                ("ALIAS", "Al", .3, lambda: f"[x |-> x, y |-> y, b |-> {let(False)}, c |-> LET f == {{n \\in 0..4 : n # x}} g == f IN g']")]:
            if rng.random() < chance:
                defs.append(f"{d} == {e()}")
                cfg.append(f"{keyword} {d}")
        return (f"---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLES x, y\n{OPERATORS}Init == {self.init()}\nNext == {nxt}\n"
                f"Spec == Init /\\ [][Next]_<<x, y>>{fair}\n" + "\n".join(defs) + "\n====\n"), "\n".join(cfg) + "\n"


def verdict(outcome):
    code, counts, _ = outcome
    # TLC ends with 255, not 75, where a fairness condition's action is what fails
    return "violated" if code in (12, 13) else "failed" if code in (75, 76, 255) else code, counts


def check(command, options, name, directory):
    done = subprocess.run(command + options + ["-noGenerateSpecTE", "-config", name + ".cfg", name], cwd=directory,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=300)
    counts = re.search(r"^\d+ states generated, \d+ distinct", done.stdout, re.M)
    trace = re.findall(r"^(?:/\\ .*|State \d+: S.*)", done.stdout, re.M)
    if done.returncode == 150:
        sys.exit(f"{command[0]} refuses {name}, which checks nothing:\n{done.stdout}\n{(directory / (name + '.tla')).read_text()}")
    if "TLC cannot handle this conjunct of the spec" in done.stdout:
        return None
    return done.returncode, counts[0] if counts and done.returncode == 0 else None, trace


def failures(theirs, ours):
    """The modes in which an engine's outcomes are not TLC's."""
    wrong = [" ".join(o) or "default" for o, x in zip(MODES, ours) if verdict(x) != verdict(theirs)
             # with fairness, -strict judges a property once the search is done: a state it cannot expand comes first
             and not (o == ["-strict"] and verdict(theirs)[0] == "violated" and verdict(x)[0] == "failed")
             # and it takes P \/ TRUE for TRUE where P fails, which TLC reports
             and not (o == ["-strict"] and verdict(theirs)[0] == "failed")]
    return wrong or (["trace"] if theirs[0] == ours[0][0] == 12 and ours[0][2] != theirs[2] else [])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("engine")
    parser.add_argument("--tlc", required=True)
    parser.add_argument("--base")
    parser.add_argument("--runs", type=int, default=200)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--keep", help="a directory to keep failing models in")
    args = parser.parse_args()
    engine, tlc = [str(Path(args.engine).resolve())], shlex.split(args.tlc)
    lets = Lets(random.Random(args.seed))
    failed = regressions = base_failed = left_out = 0
    codes = collections.Counter()
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(args.jobs) as pool:
        tmp = Path(tmp)
        (tmp / "Bound.tla").write_text(INSTANCED)
        names = [f"L{i}" for i in range(args.runs)]
        for name in names:
            for suffix, text in zip((".tla", ".cfg"), lets.model(name)):
                (tmp / (name + suffix)).write_text(text)

        def one(name):
            theirs = check(tlc, ["-metadir", str(tmp / ("meta" + name))], name, tmp)
            ours = [check(engine, options, name, tmp) for options in MODES]
            base = [check([str(Path(args.base).resolve())], options, name, tmp) for options in MODES] if args.base else None
            return name, theirs, ours, base

        for name, theirs, ours, base in pool.map(one, names):
            if theirs is None:
                left_out += 1
                continue
            codes[theirs[0]] += 1
            wrong = failures(theirs, ours)
            new = [m for m in wrong if base and m not in failures(theirs, base)]
            base_failed += base is not None and bool(failures(theirs, base))
            if wrong:
                failed += 1
                regressions += bool(new)
                text = "".join((tmp / (name + s)).read_text() for s in (".tla", ".cfg"))
                print(f"FAIL {name} seed {args.seed}: {', '.join(wrong)}{'; REGRESSION in ' + ', '.join(new) if new else ''}\n{text}"
                      f"--- TLC {theirs[:2]}, engine {[x[:2] for x in ours]}\n", flush=True)
                if args.keep:
                    Path(args.keep).mkdir(parents=True, exist_ok=True)
                    (Path(args.keep) / f"{name}s{args.seed}.tla").write_text(text)
    print(f"TLC's exit statuses: {dict(codes)}")
    if args.base:
        print(f"{args.base} fails {base_failed} of them; regressions from it: {regressions}")
    print(f"{args.runs - left_out - failed}/{args.runs - left_out} models of bound names checked as TLC checks them, {left_out} left out")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
