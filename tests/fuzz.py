"""Fuzz manyan.

usage: fuzz.py crash ENGINE [--runs N] [--seed S]
       fuzz.py fmt ENGINE [--sany "SANY CMD"] [--runs N] [--seed S]
       fuzz.py lint ENGINE [--sany "SANY CMD"] [--runs N] [--seed S]
       fuzz.py typecheck ENGINE [--runs N] [--seed S]
       fuzz.py sym ENGINE [--runs N] [--seed S]
       fuzz.py workers ENGINE [--runs N] [--seed S]
       fuzz.py diff ENGINE --tlc "TLC CMD" [--runs N] [--seed S]
       fuzz.py sim ENGINE --tlc "TLC CMD" [--sem SEM] [--runs N] [--seed S]
       fuzz.py check ENGINE --tlc "TLC CMD" [--runs N] [--seed S]
       fuzz.py live ENGINE --tlc "TLC CMD" [--runs N] [--seed S]
       fuzz.py prove ENGINE --tlapm TLAPM [--runs N] [--seed S]
       fuzz.py sem ENGINE --sem SEM [--runs N] [--seed S]
       fuzz.py grid ENGINE --tlc "TLC CMD" --sem SEM
       fuzz.py modules ENGINE --tlc "TLC CMD" --sem SEM [--runs N] [--seed S] [--keep DIR]
       fuzz.py layout ENGINE --tlc "TLC CMD" --sem SEM [--runs N] [--seed S] [--keep DIR]
       fuzz.py notation ENGINE --tlc "TLC CMD" --sem SEM [--runs N] [--seed S] [--keep DIR]
       fuzz.py config ENGINE --tlc "TLC CMD" --sem SEM [--runs N] [--seed S] [--keep DIR]
       fuzz.py traces ENGINE --tlc "TLC CMD" --sem SEM [--runs N] [--seed S]
       fuzz.py itf ENGINE --sem SEM [--runs N] [--seed S]
       fuzz.py validate ENGINE --sem SEM [--runs N] [--seed S]
       fuzz.py mbt LIB --sem SEM [--runs N] [--seed S]
       fuzz.py apalache "APALACHE CMD" --sem SEM [--runs N] [--seed S]

crash: mutates the models of tests/spec and runs the engine (a sanitizer
build) on each, half of them as random simulations (-simulate or
-generate); it must exit with one of its statuses, without a signal or a
sanitizer report.

fmt: mutates modules from tests/fmt, tests/lint and tests/spec and runs
`ENGINE -fmt` (a sanitizer build) on each; it must exit 0 or 150 without
a signal, timeout or sanitizer report, and every module that formats must
be idempotent and preserve all comments. With --sany, every SANY-valid
input must also format to a SANY-valid module.

lint: mutates modules from tests/lint and tests/spec and runs
`ENGINE -lint` (a sanitizer build) on each; it must exit 0 or 150 without
a signal, timeout or sanitizer report. With --sany, also generates tricky
grammar and level cases and compares `-lint` outcomes against SANY.

typecheck: mutates modules from tests/typecheck and tests/symbolic and
runs `ENGINE -typecheck` (a sanitizer build) on each; it must exit in
{0, 120, 150, 255} without a signal, timeout or sanitizer report.

sym: generates small typed finite-state specs and compares
`ENGINE -symbolic -length K` against explicit `ENGINE` (safety, deadlock,
and temporal properties).

sim: runs models of tests/spec as random simulations (-simulate or
-generate, sometimes with -continue), with random seeds and depths, with
the engine and with TLC; they must print the same (but see live), or,
with --sem, where both violate a temporal property, the engine's
counterexample be a fair behavior that violates it by SEM: TLC prints a
simulation's first states instead (docs/manual.md).

check: checks models of tests/spec with random options (-deadlock,
-continue, -difftrace, -nowarning, -view, -metadir of missing parents),
the engine with one or four workers, and with TLC; they must print the
same (but see live). Every option TLC's -help lists must be one the
engine takes, or one docs/manual.md's Limitations name; given "" or "x",
the engine must refuse it where TLC does, and only there.

live: checks a random temporal property (including constants, ~, LET,
nested WF/SF, keyword subscripts, level-0 overrides, higher-order
actions and properties, INSTANCE, nested ~>, the prime of a selected
function of the variable, and now and then an expression that fails),
sometimes with an invariant, of a random state graph under random
fairness with the engine (one worker or four) and with TLC, both with
the random options of check and the same random fingerprint polynomial
(-fp); they must print the same, but for a cycle
back into its first state, which TLC prints stuttering and the engine
`Back to state i` (docs/standards/tla2.md §10.5).

prove: makes random constant expressions, evaluates each with the engine,
and asks TLAPS (--tlapm) to prove that the expression equals the value
printed, or else that it does not. A proof of the negation is a finding:
the engine's value contradicts TLA+'s semantics, whatever TLC prints.
What TLAPS proves neither way is inconclusive and left out.

sem: makes the expressions of prove and asks SEM, the reference semantics
of lean/, whether each equals the value the engine prints. Another value
is a finding; an expression whose value TLA+ leaves unspecified, or the
reference cannot compute, is left out. The reference also compares each
expression with twins written otherwise, its sets kept unevaluated or
its functions recursive: where both have a value, it is one. And with
parentheses dropped at random: SEM must read it as the engine does,
whose parser is SANY's, so find it the value the engine prints. And SEM
writes each back as TLA+ (`manyan-sem print`): its parser must read the
writing back as the expression.

grid: not random: each operator of the standard modules (and TLC's,
Bags', the set, function, record and tuple forms) applied to each value
of a table (of each kind, wrong kinds too, and values equal to another
but built otherwise) at each of its places, and = and {_, _} of every
two values. The engine must print what TLC prints, value or error, but
where TLC fails in Java (an exception, an internal check) and the engine
otherwise; with -strict, its value must be SEM's, and it must have one
wherever SEM has.

workers: checks random models of 10^4 to 3*10^5 states, past the
thresholds where workers expand levels, compute fingerprints and
evaluate temporal conditions, with one worker and with four, under
random options; they must print the same.

diff: makes random constant expressions (including lazy functions in
sets, out-of-domain EXCEPT, nested @, empty lazy sets, and AssertError
recovery) and small CONSTANT/Init/Next/SYMMETRY models (errors of the
next state, applied at once or kept in its value), checking them
with the engine and with TLC; they must print the same.

modules: makes worlds of modules that extend and instantiate each
other (LOCAL definitions under names the main module defines too,
constants substituted by instances with and without a name, with
parameters and inside LET, there using a definition's parameter, a
RECURSIVE that is not LOCAL, a LET RECURSIVE, a configuration's D = [N] e and
D <- [N] E) whose main module prints a tuple of numbers. The engine must
print what TLC prints, and SEM find the tuple equal to it. A world SANY
rejects is left out.

layout: as modules, worlds of one module whose definitions are bulleted
lists of /\\ and \\/, nested at columns a little apart, parenthesized and
followed by an operator, with items on two lines, items that are IF, a
quantifier, CASE or LET over lists: how SANY reads their layout decides
what they are.

notation: as modules, worlds of one module that defines a few of the
infix operators a module may, and prints chains of them, and of + * -
\\div, without parentheses: their precedence decides how they group.

config: as modules, worlds of a module of constants and a configuration
that gives them values in the forms people write (see config_world).

traces: counterexamples whose variable takes random values in turn (the
values sem mode prints, strings with escapes, values long enough that
TLC breaks them over lines), as TLC prints them, with -difftrace or
not, its module extending TLC or not: SEM must read each as a behavior
whose last state violates the invariant, or, a lasso back to an earlier
state or stuttering, as one that violates a liveness property.

itf: as traces, of a variable of a random type (sets, sequences, tuples,
functions, records of numbers, strings, Booleans), as manyan -symbolic
-run-dir writes them in ITF: manyan's writer against manyan-sem's reader.

validate: behaviors manyan's simulator walks in random models, some of
them changed, some naming only some variables, in ITF: -validateTrace
against `manyan-sem validate`, whose search lean/Manyanlib/Ref/Validate.lean proves.

mbt: the initial states and successors manyan.mbt's Model gives, walking
random models breadth first, against `manyan-sem next` of the path walked.

apalache: Apalache's verdicts on random models typed for it, of bounded
length, against lean/: no error where lean/ has none that soon, and each
ITF counterexample a behavior violating an invariant first at its end.
"""
import argparse
import collections
import json
import random
import re
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests"))
import spec_runner  # noqa: E402

MEMORY = 3000   # MB, for TLC too
STATUSES = {0, 1, 10, 11, 12, 13, 14, 75, 76, 77, 150, 151, 255}
TC_STATUSES = {0, 120, 150, 255}
STRINGS = ['"a"', '"b"', '"ab"', '""']
TOKEN = re.compile(r"\\[A-Za-z]+|[A-Za-z_][A-Za-z0-9_]*|\d+|\"[^\"\n]*\"|<<|>>|\|->|==|/\\|\\/|~>|\[\]|<>|::|:>|@@|[^\s\w]|\s+")
VOCAB = {
    "word": [
        "TRUE", "FALSE", "BOOLEAN", "STRING", "Nat", "Int", "SUBSET", "UNION",
        "DOMAIN", "EXCEPT", "LET", "IN", "CASE", "OTHER", "CHOOSE", "ENABLED",
        "UNCHANGED", "LAMBDA", "RECURSIVE", "INSTANCE", "WITH", "IF", "THEN",
        "ELSE", "IsFiniteSet", "PrintT",
    ],
    "symbol": [
        "~>", "[]", "<>", "::", "@", "|->", ":>", "@@", "/\\", "\\/", "\\in",
        "\\notin", "\\cup", "\\cap", "\\", "\\X", "->", "'", "<<", ">>",
    ],
    "number": ["0", "1", "-1", "2147483648"],
    "string": ['""', '"a"', '"\\""', '"a\\nb"'],
}


def kind(token):
    if token[0].isdigit():
        return "number"
    if token[0].isalpha() or token[0] == "_":
        return "word"
    if token[0] == '"':
        return "string"
    return "symbol"


def mutate(text, rng):
    """Mostly swaps a token for another of its kind (or from VOCAB), so most mutants parse."""
    tokens = TOKEN.findall(text)
    spots = [i for i, t in enumerate(tokens) if not t.isspace()]
    if not spots:
        return text
    by_kind = {}
    for i in spots:
        by_kind.setdefault(kind(tokens[i]), []).append(tokens[i])
    for _ in range(rng.randint(1, 3)):
        i = rng.choice(spots)
        if not tokens[i]:
            continue
        choice = rng.random()
        if choice < 0.55:
            k = kind(tokens[i])
            tokens[i] = str(rng.randint(0, 12)) if k == "number" else rng.choice(by_kind[k])
        elif choice < 0.75:
            k = kind(tokens[i])
            tokens[i] = rng.choice(VOCAB[k])
        elif choice < 0.88:
            tokens[i] = ""
        else:
            tokens[i] = tokens[i] + " " + rng.choice([tokens[rng.choice(spots)], rng.choice(VOCAB["word"]), rng.choice(VOCAB["symbol"])])
    return "".join(tokens)


def run(engine, name, directory, timeout, options=()):
    try:
        done = subprocess.run(engine + list(options) + ["-config", name + ".cfg", name], cwd=directory, timeout=timeout,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
    except subprocess.TimeoutExpired:
        return None, ""
    return done.returncode, done.stdout


def crash(engine, runs, seed):
    rng = random.Random(seed)
    seeds = sorted((ROOT / "tests/spec").rglob("*.tla"))
    seeds = [p for p in seeds if p.suffixes == [".tla"] and ".files" not in str(p)]
    failed = timeouts = 0
    for i in range(runs):
        path = rng.choice(seeds)
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            spec_runner.stage(path, directory)
            text = mutate(path.read_text(), rng)
            (directory / path.name).write_text(text)
            if rng.random() < 0.25:
                cfg = directory / (path.stem + ".cfg")
                if cfg.exists():
                    cfg.write_text(mutate(cfg.read_text(), rng))
            options = spec_runner.options(path)
            if not options and rng.random() < 0.5:
                options = [rng.choice(["-simulate", "-generate"]), "num=5", "-depth", "20", "-seed", str(rng.randint(0, 999))]
            code, out = run(engine, path.stem, directory, 10, options)
            if code is None:
                timeouts += 1
            elif code not in STATUSES or "runtime error" in out or "Sanitizer" in out:
                failed += 1
                kept = ROOT / ".obj" / f"crash-{seed}-{i}.tla"
                kept.parent.mkdir(exist_ok=True)
                kept.write_text(text)
                print(f"FAIL {path.relative_to(ROOT)} {' '.join(options)} exit {code}, kept as {kept.relative_to(ROOT)}")
                print(out[-2000:])
    print(f"{runs - failed}/{runs} mutated models ran without crashing ({timeouts} timed out)")
    return failed


class Gen:
    """Random constant expressions of several types, including lazy values, EXCEPT, and error recovery."""

    def __init__(self, rng):
        self.rng = rng
        self.bound = []

    def pick(self, *options):
        return self.rng.choice(options)()

    def int(self, d=0):
        r = self.rng
        leaf = [lambda: str(r.randint(-3, 9))] + [lambda: x for x, t in self.bound if t == "int"][:1]
        if d > 2:
            return r.choice(leaf)()
        n = lambda: self.int(d + 1)
        return self.pick(
            *leaf,
            lambda: f"({n()} + {n()})",
            lambda: f"({n()} - {n()})",
            lambda: f"({n()} * {n()})",
            lambda: f"({n()} \\div {r.randint(1, 4)})",
            lambda: f"({n()} % {r.randint(1, 4)})",
            lambda: f"(-{n()})",
            lambda: f"(IF {self.bool(d + 1)} THEN {n()} ELSE {n()})",
            lambda: f"Cardinality({self.set(d + 1)})",
            lambda: f"Cardinality({self.big(d + 1)})",
            lambda: f"Len({self.seq(d + 1)})",
            lambda: f"Head({self.seq(d + 1)})",
            lambda: f"({n()} ^ {r.randint(0, 3)})",
            lambda: self.choose(d, "int"),
            lambda: f"{self.record(d + 1)}.a",
            lambda: f"{self.fcn(d + 1)}[{r.randint(0, 4)}]",
            lambda: self.lazy_fcn(d),
            lambda: "({}{}[{}])".format(*self.recursive(d, self.rng.choice(["0..4", "Nat"])), r.randint(-1, 5)),
            lambda: f"(LET y == {n()} IN y + {n()})",
            lambda: f"(CASE {self.bool(d + 1)} -> {n()} [] {self.bool(d + 1)} -> {n()} [] OTHER -> {n()})",
            lambda: f"(IF AssertError(\"bad\", [i \\in {{1, 2}} |-> i][0]) THEN {n()} ELSE {n()})",
        )

    def bool(self, d=0):
        r = self.rng
        if d > 2:
            return r.choice(["TRUE", "FALSE", f"({self.int(d)} < {self.int(d)})"])
        b = lambda: self.bool(d + 1)
        return self.pick(
            lambda: r.choice(["TRUE", "FALSE"]),
            lambda: f"({self.int(d + 1)} < {self.int(d + 1)})",
            lambda: f"({self.int(d + 1)} = {self.int(d + 1)})",
            lambda: f"({self.int(d + 1)} \\in {self.set(d + 1)})",
            lambda: f"({self.int(d + 1)} \\in {self.lazy(d + 1)})",
            lambda: f"({self.set(d + 1)} \\subseteq {self.lazy(d + 1)})",
            lambda: f"({self.set(d + 1)} \\subseteq {self.set(d + 1)})",
            lambda: f"(~{b()})",
            lambda: f"({b()} /\\ {b()})",
            lambda: f"({b()} \\/ {b()})",
            lambda: f"({b()} => {b()})",
            lambda: f"({b()} <=> {b()})",
            lambda: self.quantifier(d),
            lambda: f"({self.seq(d + 1)} = {self.seq(d + 1)})",
            lambda: f"({self.fcn(d + 1)} = {self.fcn(d + 1)})",
            lambda: f"({self.fcn(d + 1)} = {self.seq(d + 1)})",
            lambda: f"({self.set(d + 1)} = {self.set(d + 1)})",
            lambda: f"({self.seq(d + 1)} \\in Seq({self.set(d + 1)}))",
            lambda: f"([a |-> {self.seq(d + 1)}] \\in [a : Seq({self.set(d + 1)})])",
            lambda: f"({self.record(d + 1)} = {self.record(d + 1)})",
            lambda: f"({self.record(d + 1)} \\in [a: {self.set(d + 1)}, b: BOOLEAN])",
            lambda: f"({r.choice(STRINGS)} = {r.choice(STRINGS)})",
            lambda: f"IsFiniteSet({self.lazy(d + 1)})",
            lambda: f"IsFiniteSet([{{}} -> {self.lazy(d + 1)}])",
            lambda: f"IsFiniteSet([{self.lazy(d + 1)} -> {{}}])",
            lambda: f"IsFiniteSet({{}} \\X {self.lazy(d + 1)})",
            lambda: f"(AssertError(\"bad\", <<1>>[2]) /\\ {b()})",
        )

    def bind(self, body):
        name = f"x{len(self.bound)}"
        self.bound.append((name, "int"))
        try:
            return name, body()
        finally:
            self.bound.pop()

    def quantifier(self, d):
        s = self.set(d + 1)
        q = self.rng.choice(["\\A", "\\E"])
        x, p = self.bind(lambda: self.bool(d + 1))
        return f"({q} {x} \\in {s} : {p})"

    def choose(self, d, _):
        s = self.set(d + 1)
        x, p = self.bind(lambda: self.bool(d + 1))
        return f"(CHOOSE {x} \\in {s} : {p})"

    def lazy(self, d):
        """An infinite set of integers, which TLC keeps unevaluated."""
        s = lambda: self.set(d + 1)
        x, p = self.bind(lambda: self.bool(d + 1))
        return self.pick(
            lambda: self.rng.choice(["Nat", "Int"]),
            lambda: f"{{{x} \\in Nat : {p}}}",
            lambda: f"(Nat \\ {s()})",
            lambda: f"({s()} \\cup Int)",
            lambda: f"(UNION {{{s()}, Nat}})",
        )

    def recursive(self, d, dom):
        """A function on dom that applies itself: the LET that defines it, and its name."""
        g = f"g{len(self.bound)}"
        x, step = self.bind(lambda: self.int(d + 1))
        return f"LET {g}[{x} \\in {dom}] == IF {x} <= 1 THEN {self.int(d + 1)} ELSE {g}[{x} - 1] + {step} IN ", g

    def lazy_fcn(self, d):
        x, e = self.bind(lambda: self.int(d + 1))
        return f"[{x} \\in {self.rng.choice(['Nat', 'Int'])} |-> {e}][{self.rng.randint(-1, 5)}]"

    def set(self, d=0):
        r = self.rng
        n = lambda: self.int(d + 1)
        if d > 2:
            return r.choice(["{}", f"{{{n()}}}", f"({r.randint(0, 2)}..{r.randint(0, 4)})"])
        s = lambda: self.set(d + 1)
        return self.pick(
            lambda: "{" + ", ".join(n() for _ in range(r.randint(0, 4))) + "}",
            lambda: f"({r.randint(-2, 2)}..{r.randint(-1, 5)})",
            lambda: f"({s()} \\cup {s()})",
            lambda: f"({s()} \\cap {s()})",
            lambda: f"({s()} \\ {s()})",
            lambda: self.filter(d),
            lambda: self.image(d),
            lambda: f"(DOMAIN {self.seq(d + 1)})",
            lambda: f"(DOMAIN {self.fcn(d + 1)})",
            lambda: f"(UNION {{{s()}, {s()}}})",
            lambda: f"({s()} \\cap {self.lazy(d + 1)})",
            lambda: f"({s()} \\ {self.lazy(d + 1)})",
        )

    def small_set(self, d=0):
        r = self.rng
        return r.choice(["{}", f"{{{r.randint(0, 2)}}}", f"({r.randint(0, 1)}..{r.randint(1, 2)})"])

    def big(self, d=0):
        """A set of non-integer values, including mixed V_LAMBDA / tuple / record unions and empty lazy sets."""
        s = lambda: self.set(d + 1)
        sm = lambda: self.small_set(d + 1)
        return self.pick(
            lambda: f"(DOMAIN {self.record(d + 1)})",
            lambda: "{" + ", ".join(self.rng.sample(STRINGS, self.rng.randint(0, 3))) + "}",
            lambda: f"(SUBSET {sm()})",
            lambda: "(SUBSET {})",
            lambda: f"({sm()} \\X {sm()})",
            lambda: f"({{}} \\X {self.lazy(d + 1)})",
            lambda: f"[{sm()} -> {sm()}]",
            lambda: f"[{{}} -> {self.lazy(d + 1)}]",
            lambda: f"[{self.lazy(d + 1)} -> {{}}]",
            lambda: f"[a: {sm()}, b: BOOLEAN]",
            lambda: f"{{{self.seq(d + 1)}, {self.seq(d + 1)}}}",
            lambda: f"({{{self.fcn(d + 1)}}} \\cup {{{self.seq(d + 1)}}})",
            lambda: f"({{{self.fcn(d + 1)}}} \\cup {{{self.fcn(d + 1)}}})",
            lambda: f"({{{self.fcn(d + 1)}}} \\cup {{{self.record(d + 1)}}})",
            lambda: f"{{{s()}, {s()}, {s()}}}",
            lambda: f"{{{self.record(d + 1)}, {self.record(d + 1)}}}",
            lambda: f"{{<<{self.int(d + 1)}, {self.rng.choice(STRINGS)}>>, <<{self.int(d + 1)}, {self.rng.choice(STRINGS)}>>}}",
            lambda: f"{{({self.int(d + 1)} :> {self.int(d + 1)} @@ {self.rng.choice(STRINGS)} :> {self.bool(d + 1)})}}",
        )

    def filter(self, d):
        s = self.set(d + 1)
        x, p = self.bind(lambda: self.bool(d + 1))
        return f"{{{x} \\in {s} : {p}}}"

    def image(self, d):
        s = self.set(d + 1)
        x, e = self.bind(lambda: self.int(d + 1))
        return f"{{{e} : {x} \\in {s}}}"

    def seq(self, d=0):
        r = self.rng
        n = lambda: self.int(d + 1)
        if d > 2:
            return "<<" + ", ".join(n() for _ in range(r.randint(0, 3))) + ">>"
        q = lambda: self.seq(d + 1)
        return self.pick(
            lambda: "<<" + ", ".join(n() for _ in range(r.randint(0, 4))) + ">>",
            lambda: f"Append({q()}, {n()})",
            lambda: f"({q()} \\o {q()})",
            lambda: f"SubSeq({q()}, {r.randint(1, 2)}, {r.randint(0, 3)})",
            lambda: f"Tail({q()})",
            lambda: f"SelectSeq({q()}, LAMBDA v : v > {n()})",
            lambda: f"[{q()} EXCEPT ![{r.randint(0, 4)}] = @ * 2]",
            lambda: f"[{self.fcn(d + 1)} EXCEPT ![{r.randint(0, 4)}] = {n()}]",
            lambda: f"SortSeq({q()}, {r.choice(['<', '>'])})",
            lambda: "({}{})".format(*self.recursive(d, f"1..{r.randint(0, 3)}")),
        )

    def fcn(self, d=0):
        r = self.rng
        dom = r.choice([f"(1..{r.randint(0, 3)})", "{}", "{0, 2}"])
        x, e = self.bind(lambda: self.int(d + 1))
        base = f"[{x} \\in {dom} |-> {e}]"
        if d >= 2 or r.random() < 0.45:
            return base
        k = r.randint(0, 3)
        return r.choice([
            f"[{base} EXCEPT ![{k}] = {self.int(d + 1)}]",
            f"[{base} EXCEPT ![{k}] = LET y == @ IN y + 1]",
            f"[{base} EXCEPT ![{k}] = Cardinality({{z \\in {{0, 1, 2}} : z = @}})]",
        ])

    def record(self, d=0):
        r = [f"[a |-> {self.int(d + 1)}, b |-> {self.bool(d + 1)}]"]
        if d < 2:
            r.append(f"[{self.record(d + 1)} EXCEPT !.a = {self.int(d + 1)}]")
            r.append(f"[{self.record(d + 1)} EXCEPT !.a = LET y == @ IN y + 1]")
        return self.rng.choice(r)

    def any(self):
        return self.pick(self.int, self.bool, self.set, self.big, self.seq, self.fcn, self.record)


def batch_output(command, exprs):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        lines = "\n".join(f"ASSUME PrintT({e})" for e in exprs)
        (directory / "F.tla").write_text(
            "---- MODULE F ----\nEXTENDS Integers, Sequences, FiniteSets, TLC, TLCExt\n"
            f"{lines}\n====\n"
        )
        (directory / "F.cfg").write_text("")
        code, out = run(command, "F", directory, 60)
        return spec_runner.normalize(out, directory, nested=False) + f"exit {code}\n"


# TLC's :> and @@, which print a function, for TLAPS (which has no TLC).
PROVE_HEAD = """EXTENDS Integers, Sequences, FiniteSets, TLAPS
d :> e == [x \\in {d} |-> e]
f @@ g == [x \\in (DOMAIN f) \\cup (DOMAIN g) |-> IF x \\in DOMAIN f THEN f[x] ELSE g[x]]
"""
PROVE_BY = "BY SMTT(3), Zenon, IsaT(20) DEF :>, @@"
NONSTANDARD = re.compile(r"AssertError|SortSeq")   # operators TLAPS and lean/ do not define


def values(engine, exprs):
    """The value the engine prints for each expression, None where it fails."""
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        lines = "".join(f'ASSUME PrintT("@{i}")\nASSUME PrintT({e})\n' for i, e in enumerate(exprs))
        (directory / "F.tla").write_text(f"---- MODULE F ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\n{lines}====\n")
        (directory / "F.cfg").write_text("")
        code, out = run(engine, "F", directory, 60, ["-nowarning"])
    if code != 0:
        return [values(engine, [e])[0] for e in exprs] if len(exprs) > 1 else [None]
    found, current = {}, None
    for line in out.splitlines():
        marker = re.fullmatch(r'"@(\d+)"', line)
        if marker:
            current = int(marker.group(1))
            found[current] = []
        elif current is not None and not line.startswith(("Finished computing", "Model checking")):
            found[current].append(line.strip())
        else:
            current = None
    return [" ".join(found[i]) if found.get(i) else None for i in range(len(exprs))]


def unproved(tlapm, claims):
    """The indices of claims TLAPS does not prove."""
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        lines = "".join(f"THEOREM {c} {PROVE_BY}\n" for c in claims)
        (directory / "P.tla").write_text(f"---- MODULE P ----\n{PROVE_HEAD}{lines}====\n")
        first = 2 + PROVE_HEAD.count("\n")   # the line of the first THEOREM
        _, out, code, killed = spec_runner.guarded([tlapm, "--nofp", "--threads", "2", "P.tla"],
                                                   directory, 60 + 10 * len(claims), MEMORY)
    if killed:
        return set(range(len(claims)))
    if code != 0 and "obligations failed" not in out:
        raise RuntimeError(f"tlapm cannot check\n{lines}{out}")
    failing = {int(m) - first for m in re.findall(r'^File "\./P\.tla", line (\d+), char', out, re.M)}
    return {i for i in failing if 0 <= i < len(claims)}


class Unevaluated(Gen):
    """Gen's expressions, with each set kept unevaluated: the same value written otherwise."""

    def set(self, d=0):
        # the set parenthesized: UNION S \cup T has overlapping precedences (Table 6)
        return f"(({super().set(d)}) \\cup {{u \\in Nat : FALSE}})"


class Recursive(Gen):
    """Gen's expressions, with each function and sequence a recursive function."""

    def fcn(self, d=0):
        return self.recursive_twin(super().fcn(d))

    def seq(self, d=0):
        return self.recursive_twin(super().seq(d))

    @staticmethod
    def recursive_twin(f):
        """f is in the body too, and SANY refuses a name bound again in scope: h and k take the number of twins in f."""
        n = f.count("LET h")
        return f"(LET h{n}[k{n} \\in DOMAIN {f}] == {f}[k{n}] IN h{n})"


def standard(rng, n, gen=Gen):
    """n random expressions of the standard modules."""
    exprs = []
    while len(exprs) < n:
        e = gen(rng).any()
        if not NONSTANDARD.search(e):
            exprs.append(e)
    return exprs


def valued(engine, exprs):
    """The expressions with the values the engine prints; a function TLC
    cannot evaluate prints with its body's place, no value."""
    return [(e, v) for e, v in zip(exprs, values(engine, exprs)) if v is not None and "<expression" not in v]


def prove(engine, tlapm, runs, seed):
    rng = random.Random(seed)
    failed = proved = 0
    size = 25
    for b in range(0, runs, size):
        exprs = standard(rng, min(size, runs - b))
        pairs = valued(engine, exprs)
        left = unproved(tlapm, [f"({e}) = ({v})" for e, v in pairs])
        proved += len(pairs) - len(left)
        doubted = [pairs[i] for i in sorted(left)]
        wrong = unproved(tlapm, [f"({e}) # ({v})" for e, v in doubted])
        for i, (e, v) in enumerate(doubted):
            if i not in wrong:
                failed += 1
                print(f"FAIL TLAPS proves {e} # {v}, the value manyan prints")
    print(f"{proved}/{runs} random expressions proved equal to manyan's value, {failed} proved unequal")
    return failed


def left_out(answers):
    """How many of lean/'s answers say why it gave none (`unknown: ...`,
    `undefined: ...`), by the word before the colon: a rate that grows is
    lean/ checking less, which no test fails for."""
    why = collections.Counter(a.split(":")[0] for a in answers if a.startswith(("unknown:", "undefined:", "error:", "killed:", "ref ")))
    return ", ".join(f"{n} {k}" for k, n in why.most_common()) or "none"


def unparenthesized(e, rng):
    """e with each pair of parentheses, but an application's, dropped at even odds."""
    stack, drop = [], set()
    for i, ch in enumerate(e):
        if ch == "(":
            stack.append(i)
        elif ch == ")" and stack:
            a = stack.pop()
            before = e[:a].rstrip()
            if not (before and (before[-1].isalnum() or before[-1] in "_])")) and rng.random() < 0.5:
                drop |= {a, i}
    return " ".join("".join(" " if i in drop else ch for i, ch in enumerate(e)).split())


def ref(engine, reference, runs, seed):
    rng = random.Random(seed)
    exprs = standard(rng, runs)
    pairs = valued(engine, exprs)
    done = subprocess.run([reference], input="".join(f"{e}\t{v}\n" for e, v in pairs),
                          stdout=subprocess.PIPE, text=True, timeout=600, check=True)
    answers = done.stdout.splitlines()
    assert len(answers) == len(pairs), done.stdout
    failed = 0
    for (e, v), a in zip(pairs, answers):
        if not a.startswith(("same", "undefined:", "unknown:")):
            failed += 1
            print(f"FAIL {e}\n--- manyan\n{v}\n--- lean/\n{a}")
    same = sum(a == "same" for a in answers)
    print(f"{same}/{runs} random expressions have manyan's value by lean/, {failed} another; {left_out(answers)}")
    # An expression's value cannot depend on how its values are written:
    # not even undefined, where lean/ has a value for it.
    done = subprocess.run([reference], input="".join(f"{e}\n" for e in exprs),
                          stdout=subprocess.PIPE, text=True, timeout=600, check=True)
    open_ = [a.startswith(("undefined:", "unknown:", "error:")) for a in done.stdout.splitlines()]
    every = list(exprs)
    for gen in Unevaluated, Recursive:
        twins = standard(random.Random(seed), runs, gen)
        every += twins
        done = subprocess.run([reference], input="".join(f"{t}\t{e}\n" for t, e in zip(twins, exprs)),
                              stdout=subprocess.PIPE, text=True, timeout=600, check=True)
        answers = done.stdout.splitlines()
        assert len(answers) == runs, done.stdout
        wrong = [(t, a) for t, o, a in zip(twins, open_, answers)
                 if not a.startswith(("same", "unknown:")) and not (a.startswith("undefined:") and o)]
        for t, a in wrong:
            print(f"FAIL {t}\n--- lean/, written as {gen.__name__}\n{a}")
        same = sum(a == "same" for a in answers)
        print(f"{same}/{runs} have that value by lean/ written as {gen.__name__}, {len(wrong)} another; "
              f"{left_out(answers)}")
        failed += len(wrong)
    rng = random.Random(seed)
    pairs = valued(engine, [unparenthesized(e, rng) for e in exprs])
    done = subprocess.run([reference], input="".join(f"{e}\t{v}\n" for e, v in pairs),
                          stdout=subprocess.PIPE, text=True, timeout=600, check=True)
    answers = done.stdout.splitlines()
    wrong = [(e, v, a) for (e, v), a in zip(pairs, answers) if not a.startswith(("same", "undefined:", "unknown:"))]
    for e, v, a in wrong:
        print(f"FAIL {e}\n--- manyan\n{v}\n--- lean/, with fewer parentheses\n{a}")
    print(f"{sum(a == 'same' for a in answers)}/{len(pairs)} with fewer parentheses have manyan's value by lean/, "
          f"{len(wrong)} another; {left_out(answers)}")
    # SEM writes each expression back as TLA+, and its parser reads the writing back as it.
    every += [e for e, _ in pairs]
    done = subprocess.run([reference, "print"], input="".join(f"{e}\n" for e in every),
                          stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, timeout=600)
    answers = done.stdout.splitlines()
    assert len(answers) == len(every), done.stdout
    unread = [(e, a) for e, a in zip(every, answers) if " reads back as " in a or " does not read: " in a]
    for e, a in unread:
        print(f"FAIL {e}\n--- lean/, written back\n{a}")
    written = sum(not a.startswith("error:") for a in answers)
    print(f"{written}/{len(every)} written back by lean/ and read back as themselves, {len(unread)} not")
    return failed + len(wrong) + len(unread)


# grid's values: one or two of each kind, and values equal to another one
# but built otherwise (<<>> and [i \in 1..0 |-> i], a record and a function
# of strings, 1..2 and {1, 2}).
GRID_VALUES = [
    "0", "1", "-1", "2147483647", "-2147483647 - 1", "TRUE", "FALSE", '"a"', '""',
    "{}", "{1, 2}", "1..2", "1..0", '{"a"}', "{{1}, {}}", "SUBSET {1}", "Nat",
    "<<>>", "[i \\in 1..0 |-> i]", "[i \\in {} |-> 0]", "<<1, 2>>", "[i \\in 1..2 |-> i]", '<<"a", TRUE>>',
    "[a |-> 1, b |-> 2]", '[k \\in {"a", "b"} |-> IF k = "a" THEN 1 ELSE 2]', '("a" :> 1 @@ "b" :> 2)',
    "(1 :> 2)", "(2 :> 1 @@ 1 :> 2)", "[{1, 2} -> {0}]", "[a : {1, 2}]", "{[a |-> 1]}", "<<{1}, [a |-> <<>>]>>",
]
# Each operator, with arguments it takes: grid puts each value at each place in turn.
GRID_OPS = [
    ("$1 + $2", "1", "2"), ("$1 - $2", "1", "2"), ("$1 * $2", "2", "3"), ("$1 \\div $2", "-7", "2"),
    ("$1 % $2", "-7", "2"), ("$1 ^ $2", "2", "3"), ("-$1", "1"), ("$1 .. $2", "1", "3"),
    ("$1 < $2", "1", "2"), ("$1 <= $2", "1", "2"), ("$1 > $2", "1", "2"), ("$1 >= $2", "1", "2"),
    ("~$1", "TRUE"), ("$1 /\\ $2", "TRUE", "FALSE"), ("$1 \\/ $2", "FALSE", "TRUE"), ("$1 => $2", "TRUE", "FALSE"),
    ("$1 <=> $2", "TRUE", "TRUE"), ("IF $1 THEN 1 ELSE 2", "TRUE"), ("$1 # $2", "1", "2"),
    ("$1 \\cup $2", "{1}", "{2}"), ("$1 \\cap $2", "{1}", "{1, 2}"), ("$1 \\ $2", "{1, 2}", "{1}"),
    ("SUBSET $1", "{1}"), ("UNION $1", "{{1}, {2}}"), ("$1 \\subseteq $2", "{1}", "{1, 2}"),
    ("$1 \\in $2", "1", "{1, 2}"), ("$1 \\notin $2", "1", "{1, 2}"), ("$1 \\X $2", "{1}", "{2}"),
    ("{x \\in $1 : TRUE}", "{1}"), ("{<<x>> : x \\in $1}", "{1}"), ("\\A x \\in $1 : x = x", "{1}"),
    ("\\E x \\in $1 : x = x", "{1}"), ("CHOOSE x \\in $1 : TRUE", "{1}"), ("Cardinality($1)", "{1, 2}"),
    ("IsFiniteSet($1)", "{1}"), ("DOMAIN $1", "<<5>>"), ("$1[$2]", "<<5, 6>>", "1"),
    ("[$1 EXCEPT ![$2] = $3]", "<<5, 6>>", "1", "0"), ("[x \\in $1 |-> x]", "{1}"), ("[$1 -> $2]", "{1}", "{2}"),
    ("$1.a", "[a |-> 1]"), ("[a |-> $1]", "1"), ("[a : $1]", "{1}"), ("<<$1>>", "1"),
    ("$1 :> $2", "1", "2"), ("$1 @@ $2", "(1 :> 2)", "(2 :> 3)"), ("Len($1)", "<<5>>"), ("Head($1)", "<<5>>"),
    ("Tail($1)", "<<5>>"), ("Append($1, $2)", "<<5>>", "6"), ("$1 \\o $2", "<<5>>", "<<6>>"),
    ("SubSeq($1, $2, $3)", "<<5, 6, 7>>", "2", "3"), ("SelectSeq($1, LAMBDA x : x = 1)", "<<1, 2>>"),
    ("$1 \\in Seq($2)", "<<1>>", "{1}"), ("SetToBag($1)", "{1}"), ("BagToSet($1)", "(1 :> 2)"),
    ("BagIn($1, $2)", "1", "(1 :> 2)"), ("CopiesIn($1, $2)", "1", "(1 :> 2)"), ("$1 (+) $2", "(1 :> 1)", "(1 :> 2)"),
    ("$1 (-) $2", "(1 :> 2)", "(1 :> 1)"), ("BagUnion($1)", "{(1 :> 1), (2 :> 1)}"),
    ("$1 \\sqsubseteq $2", "(1 :> 1)", "(1 :> 2)"), ("SubBag($1)", "(1 :> 1)"), ("BagCardinality($1)", "(1 :> 2)"),
    ("Permutations($1)", "{1, 2}"), ("SortSeq($1, LAMBDA x, y : x < y)", "<<2, 1>>"),
]


def grid_cells():
    """Each operator of GRID_OPS with each value of GRID_VALUES at each of its
    places; and = and {_, _} of every two values."""
    def fill(template, args):
        for i, a in enumerate(args, 1):
            template = template.replace(f"${i}", f"({a})")
        return template
    cells = [fill("$1 = $2", (a, b)) for a in GRID_VALUES for b in GRID_VALUES]
    cells += [fill("{$1, $2}", (a, b)) for i, a in enumerate(GRID_VALUES) for b in GRID_VALUES[i:]]
    for template, *args in GRID_OPS:
        cells += [fill(template, args[:i] + [v] + args[i + 1:]) for i in range(len(args)) for v in GRID_VALUES]
    return list(dict.fromkeys(cells))


def outcomes(command, exprs, size=200):
    """What command prints for each expression, as `ASSUME PrintT(e)`: its
    value, or the error it stops at, and then goes on from the next."""
    found = []
    while len(found) < len(exprs):
        start = len(found)
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            lines = "".join(f'ASSUME PrintT("@{i}")\nASSUME PrintT({e})\n' for i, e in enumerate(exprs[start:start + size], start))
            (directory / "F.tla").write_text("---- MODULE F ----\nEXTENDS Integers, Sequences, FiniteSets, Bags, TLC, TLCExt\n"
                                             f"{lines}====\n")
            (directory / "F.cfg").write_text("")
            _, out, code, killed = spec_runner.guarded(command + ["-config", "F.cfg", "F"], directory, 60, 1500)
            out = spec_runner.normalize(out, directory, nested=False)
        printed, current = {}, None
        for line in out.splitlines():
            marker = re.fullmatch(r'"@(\d+)"', line)
            if marker:
                current = int(marker.group(1))
                printed[current] = []
            elif current is not None:
                printed[current].append(line)
        value = lambda i: " ".join(line.strip() for line in printed[i])
        last = max(printed, default=start)
        found += [value(i) for i in range(start, last)]
        if code or killed or last not in printed:   # it stopped at last
            found.append("\n".join(printed.get(last, [])) + f"\nexit {killed or code}")
        else:
            found.append(value(last))
    return found


def failed(outcome):
    return "\nexit " in outcome


# TLC's own failure, not the expression's: an exception, an internal check, a Java object printed
JAVA_FAILURE = re.compile(r"java\.lang\.\w+(Exception|Error)|Shouldn't call|\w@[0-9a-f]{6,}\b")


def grid(engine, tlc, reference):
    exprs = grid_cells()
    ours = outcomes(engine, exprs)
    # TLC checks each of manyan's values and errors in one run, an error as
    # AssertError of its message; only where it disagrees is it run on the
    # expression alone, and manyan with it.
    tlc = tlc.split() + ["-workers", "1", "-metadir", spec_runner.metadir()]
    def probe(e, o):
        message = o.split("\n")[1:-1]
        if not failed(o) or not message:
            return e
        return "AssertError(%s, %s)" % (json.dumps("\n".join(message), ensure_ascii=False), e)
    theirs = outcomes(tlc, [probe(e, o) for e, o in zip(exprs, ours)])
    findings = java = 0
    for e, o, t in zip(exprs, ours, theirs):
        if t == ("TRUE" if probe(e, o) != e else o):
            continue
        o, t = outcomes(engine, [e])[0], outcomes(tlc, [e])[0]
        if o == t:
            continue
        if failed(o) and JAVA_FAILURE.search(t):
            java += 1
            continue
        findings += 1
        print(f"FAIL {e}\n--- manyan\n{o}\n--- TLC\n{t}")
    print(f"{len(exprs) - findings - java}/{len(exprs)} grid cells printed as TLC prints them, "
          f"{java} where TLC fails in Java and manyan otherwise, {findings} other")
    # With -strict, manyan's value is TLA+'s by lean/, and it has one wherever
    # lean/ has one it can print; as in valued, a function's body's place is none.
    strict = outcomes(engine + ["-strict", "-nowarning"], exprs)
    by_ref = judged(reference, exprs)
    pairs = [(e, s) for e, s in zip(exprs, strict) if not failed(s) and "<expression" not in s]
    answers = dict(zip([e for e, _ in pairs], judged(reference, [f"{e}\t{s}" for e, s in pairs])))
    wrong = 0
    for e, s, r in zip(exprs, strict, by_ref):
        a = answers.get(e)
        if a.startswith(("same", "undefined:", "unknown:", "killed:")) if a else r.startswith(("undefined:", "unknown:", "error:", "killed:", "<")):
            continue
        wrong += 1
        print(f"FAIL {e}\n--- manyan -strict\n{s}\n--- lean/\n{a or r}")
    same = sum(a == "same" for a in answers.values())
    print(f"{same}/{len(exprs)} grid cells have manyan -strict's value by lean/, {wrong} another or none; "
          f"{left_out(by_ref)}")
    return findings + wrong


def judged(reference, lines, size=100):
    """SEM's answer to each line, a hundred at a time, or one at a time
    where those are killed (past a minute or 1.5 GB): `killed:` where one is."""
    found = []
    for i in range(0, len(lines), size):
        chunk = lines[i:i + size]
        _, out, code, killed = spec_runner.guarded([reference], Path(tempfile.gettempdir()), 60 if size > 1 else 10, 1500,
                                                   "".join(f"{x}\n" for x in chunk).encode())
        if code == 0 and not killed and len(out.splitlines()) == len(chunk):
            found += out.splitlines()
        else:
            found += judged(reference, chunk, 1) if size > 1 else [f"killed: {killed or code}"]
    return found


class Machine:
    """A random state machine over bounded types, its universe their product."""

    TYPES = ["int", "int", "bool", "set", "fcn", "rec", "seq", "proc"]

    APALACHE = {"int": "Int", "bool": "Bool", "set": "Set(Int)", "fcn": "Int -> Int",
                "rec": "{a: Int, b: Bool}", "seq": "Seq(Int)"}

    def __init__(self, rng, symbolic=False):
        """symbolic: typed for Apalache, and without what -symbolic refuses (RECURSIVE, model values)."""
        self.rng = rng
        self.symbolic = symbolic
        names = ["x", "y", "z"][:rng.randint(1, 3)]
        types = [t for t in self.TYPES if t != "proc"] if symbolic else self.TYPES
        self.vars = {v: rng.choice(types) for v in names}
        self.k = {v: rng.randint(2, 3) for v in names}
        self.constant = False   # no variables, as in Init
        self.lets = 0
        self.actions = []       # those an ENABLED may name

    def domain(self, v):
        return {"int": f"0..{self.k[v] - 1}", "bool": "BOOLEAN", "set": "SUBSET {1, 2}",
                "fcn": "[{1, 2} -> 0..1]", "rec": "[a : 0..1, b : BOOLEAN]",
                "seq": "{<<>>, <<1>>, <<2>>, <<1, 1>>, <<1, 2>>, <<2, 1>>, <<2, 2>>}", "proc": "Procs"}[self.vars[v]]

    def of(self, t):
        return [] if self.constant else [v for v, u in self.vars.items() if u == t]

    def int(self, k, d=0):
        r = self.rng
        leaves = [lambda: str(r.randrange(k))] + [lambda v=v: v for v in self.of("int")]
        leaves += [lambda v=v: f"Cardinality({v})" for v in self.of("set")]
        leaves += [lambda v=v: f"{v}[{r.randint(1, 2)}]" for v in self.of("fcn")]
        leaves += [lambda v=v: f"{v}.a" for v in self.of("rec")]
        leaves += [lambda v=v: f"Len({v})" for v in self.of("seq")]
        leaves += [lambda v=v: f"(IF Len({v}) = 0 THEN 0 ELSE Head({v}))" for v in self.of("seq")]
        leaves += [lambda v=v: f"Sum({v})" for v in ([] if self.symbolic else self.of("set"))]
        leaves += [lambda: "Lim"]
        if d > 2:
            return f"({r.choice(leaves)()} % {k})"
        n = lambda: self.int(k, d + 1)
        return r.choice(leaves + [
            lambda: f"(({n()} + {n()}) % {k})",
            lambda: f"(({n()} * {n()} + 1) % {k})",
            lambda: f"(IF {self.bool(d + 1)} THEN {n()} ELSE {n()})",
            lambda: f"(CASE {self.bool(d + 1)} -> {n()} [] OTHER -> {n()})",
            lambda: self.let(n(), k),
            lambda: self.bound("(CHOOSE {j} \\in 0..{} : {j} = {})", k - 1, n()),
        ])() if d else f"({r.choice(leaves)()} % {k})" if r.random() < 0.3 else r.choice([
            lambda: f"(({n()} + {n()}) % {k})",
            lambda: f"(IF {self.bool(d + 1)} THEN {n()} ELSE {n()})",
            lambda: f"(({n()} + 1) % {k})",
        ])()

    def bound(self, form, *parts):
        """form with parts, {j} a fresh bound name: nested binders may not share one."""
        self.lets += 1
        return form.format(*parts, j=f"j{self.lets}")

    def let(self, e, k):
        return self.bound("(LET w{j} == {} IN (w{j} + 1) % {})", e, k)

    def bool(self, d=0):
        r = self.rng
        leaves = [lambda: r.choice(["TRUE", "FALSE"])] + [lambda v=v: v for v in self.of("bool")]
        leaves += [lambda v=v: f"{v}.b" for v in self.of("rec")]
        leaves += [lambda a=a: f"(ENABLED {a})" for a in ([] if self.constant else self.actions)]
        leaves += [lambda v=v: self.bound("(\\E {j} \\in 1..Len({}) : {}[{j}] = {})", v, v, r.randint(1, 2))
                   for v in self.of("seq")]
        leaves += [lambda v=v, w=w: f"({v} = {w})" for v in self.of("proc") for w in self.of("proc")]
        if d > 2:
            return r.choice(leaves)()
        b = lambda: self.bool(d + 1)
        i = lambda: self.int(3, d + 1)
        return r.choice(leaves + [
            lambda: f"({i()} < {i()})",
            lambda: f"({i()} = {i()})",
            lambda: f"(~{b()})",
            lambda: f"({b()} /\\ {b()})",
            lambda: f"({b()} \\/ {b()})",
            lambda: f"({b()} => {b()})",
            lambda: f"({r.randint(1, 2)} \\in {self.set(d + 1)})",
            lambda: f"({self.set(d + 1)} \\subseteq {self.set(d + 1)})",
            lambda: self.bound("(\\E {j} \\in 0..2 : {j} = {})", i()),
            lambda: self.bound("(\\A {j} \\in {} : {j} > {})", self.set(d + 1), r.randint(0, 2)),
        ] + [lambda v=v: f"({v} = {self.value(v, d + 1)})" for v in self.vars if not self.constant])()

    def set(self, d=0):
        r = self.rng
        empty = "({1} \\ {1})" if self.symbolic else "{}"   # Apalache cannot type {} alone
        leaves = [lambda: r.choice([empty, "{1}", "{2}", "{1, 2}"])] + [lambda v=v: v for v in self.of("set")]
        if d > 2:
            return r.choice(leaves)()
        s = lambda: self.set(d + 1)
        return r.choice(leaves + [
            lambda: f"({s()} \\cup {s()})",
            lambda: f"({s()} \\cap {s()})",
            lambda: f"({s()} \\ {s()})",
            lambda: self.bound("{{{j} \\in {{1, 2}} : {}}}", self.bool(d + 1)),
            lambda: f"({{{self.int(2, d + 1)} + 1}})",
        ])()

    def value(self, v, d=0):
        """An expression of v's type, in its domain."""
        t, r = self.vars[v], self.rng
        if t == "int":
            return f"({self.int(self.k[v], d)} % {self.k[v]})"
        if t == "bool":
            return self.bool(d)
        if t == "set":
            return self.set(d)
        if t == "fcn":
            base = v if r.random() < 0.6 and not self.constant else self.bound("[{j} \\in {{1, 2}} |-> {}]", self.int(2, d + 1))
            return r.choice([base, f"[{base} EXCEPT ![{r.randint(1, 2)}] = {self.int(2, d + 1)}]",
                             f"[{base} EXCEPT ![{r.randint(1, 2)}] = (@ + 1) % 2]"])
        if t == "seq":
            k = r.randint(1, 2)
            nil = "SubSeq(<<1>>, 1, 0)" if self.symbolic else "<<>>"   # Apalache cannot type <<>> alone
            base = nil if self.constant else v
            return r.choice([f"Append({nil}, {k})", nil, f"(IF Len({base}) < 2 THEN Append({base}, {k}) ELSE Tail({base}))",
                             f"(IF Len({base}) = 0 THEN {base} ELSE Tail({base}))",
                             f"(IF Len({base}) = 0 THEN {base} ELSE SubSeq({base}, 1, 1))",
                             f"({base} \\o {nil})", f"(IF Len({base}) = 2 THEN {nil} ELSE Append({base}, {k}))"])
        if t == "proc":
            return v   # which model value CHOOSE picks only TLC knows
        rec = f"[a |-> {self.int(2, d + 1)}, b |-> {self.bool(d + 1)}]"
        if self.constant:
            return rec
        return r.choice([v, rec, f"[{v} EXCEPT !.a = {self.int(2, d + 1)}]", f"[{v} EXCEPT !.b = ~@]"])

    def assign(self, v):
        r = self.rng
        return r.choice([
            lambda: f"{v}' = {self.value(v)}",
            lambda: f"{v}' = {self.value(v)}",
            lambda: f"{v}' \\in {{{self.value(v)}, {self.value(v)}}}",
            lambda: f"UNCHANGED {v}",
            lambda: f"{v}' \\in {self.domain(v)}",
            lambda: f"\\E q \\in {{{self.value(v)}, {self.value(v)}}} : {v}' = q",
            lambda: f"Keep({v})",
            lambda: f"\\E q \\in {self.domain(v)} : {v}' = q",
            lambda: f"(IF {self.bool()} THEN {v}' = {self.value(v)} ELSE {self.assign(v)})",
            lambda: f"(CASE {self.bool()} -> {v}' = {self.value(v)} [] OTHER -> {v}' \\in {self.domain(v)})",
            lambda: f"({v}' = {self.value(v)} \\/ ({self.bool()} /\\ {v}' = {self.value(v)}))",
        ])()

    def action(self):
        r = self.rng
        conj = [self.bool()] if r.random() < 0.7 else []
        vs = list(self.vars)
        if len(vs) > 1 and r.random() < 0.2:
            kept = r.sample(vs, 2)
            conj.append(f"UNCHANGED <<{', '.join(kept)}>>")
            vs = [v for v in vs if v not in kept]
        conj += [self.assign(v) for v in vs]
        r.shuffle(conj)
        # After the assignments, as TLC reads them: a guard on the next state.
        if r.random() < 0.25:
            v = r.choice(list(self.vars))
            conj.append(r.choice([f"{v}' = {self.value(v)}", f"{v}' # {self.value(v)}", f"{v}' = {v}"]))
        return "\n".join("    /\\ " + c for c in conj)

    def model(self):
        r = self.rng
        vs = list(self.vars)
        acts = [f"A{i} ==\n{self.action()}" for i in range(r.randint(1, 3))]
        names = [a.split(" ")[0] for a in acts]
        self.actions = names   # ENABLED in invariants and properties: in a guard, lean/ is cubic
        nxt = "Next ==\n" + "\n".join(f"    \\/ {a}" for a in names)
        self.constant = True
        init = "Init ==\n" + "\n".join(
            "    /\\ " + (f"{v} \\in Procs" if self.vars[v] == "proc" else r.choice([f"{v} = {self.value(v)}", f"{v} \\in {self.domain(v)}",
                                 f"{v} \\in {{{self.value(v)}, {self.value(v)}}}",
                                 f"(\\E q \\in {self.domain(v)} : {v} = q /\\ q # {self.value(v)})"])) for v in vs)
        self.constant = False
        universe = "U == [" + ", ".join(f"{v} : {self.domain(v)}" for v in vs) + "]"
        # Manyan checks the behaviors stay in the universe: lean/ explores no other state.
        props = "TypeOK ==\n" + "\n".join(f"    /\\ {self.typed(v)}" for v in vs) + "\n"
        cfg = ["INVARIANT TypeOK"]
        tuple_ = f"<<{', '.join(vs)}>>"
        if r.random() < 0.4:
            if self.symbolic:
                props += f"\\* @type: <<{', '.join(self.APALACHE[self.vars[v]] for v in vs)}>>;\n"
            fair = " /\\ ".join(f"{r.choice('WS')}F_vars({a})" for a in r.sample(names + ["Next"], r.randint(0, 2)))
            if r.random() < 0.3:
                fair += (" /\\ " if fair else "") + f"(\\A k \\in {{0, 1}} : {r.choice('WS')}F_vars(Step(k)))"
            props += f"vars == {tuple_}\nSpec == Init /\\ [][Next]_vars{' /\\ ' + fair if fair else ''}\n"
            p = r.choice([f"[]{self.bool()}", f"<>{self.bool()}", f"({self.bool()} ~> {self.bool()})",
                          f"[]<>{self.bool()}", f"<>[]{self.bool()}", f"[][{self.action_short()}]_vars",
                          f"[]<><<{r.choice(names)}>>_vars"])
            props += f"Prop == {p}\n"
            cfg += ["SPECIFICATION Spec", "PROPERTY Prop"]
        else:
            cfg += ["INIT Init", "NEXT Next"]
        if r.random() < 0.7:
            props += f"Inv == {self.bool()}\n"
            cfg.append("INVARIANT Inv")
        if r.random() < 0.15:
            props += f"Constr == {self.bool()}\n"
            cfg.append("CONSTRAINT Constr")
        if r.random() < 0.1:
            props += f"AConstr == {self.action_short()}\n"
            cfg.append("ACTION_CONSTRAINT AConstr")
        cfg.append(f"CHECK_DEADLOCK {r.choice(['TRUE', 'FALSE'])}")
        procs = "" if self.symbolic else f"Procs = {r.choice(['{p1}', '{p1, p2}'])} "
        cfg.append(f"CONSTANTS {procs}Lim = {r.randint(0, 1)}")
        if self.symbolic:
            decls = ("CONSTANT\n    \\* @type: Int;\n    Lim\nVARIABLES\n" +
                     ",\n".join(f"    \\* @type: {self.APALACHE[self.vars[v]]};\n    {v}" for v in vs) + "\n")
        else:
            decls = (f"CONSTANTS Procs, Lim\nVARIABLES {', '.join(vs)}\nRECURSIVE Sum(_)\n"
                     f"Sum(S) == IF S = {{}} THEN 0 ELSE LET e == CHOOSE e \\in S : \\A f \\in S : e <= f IN e + Sum(S \\ {{e}})\n")
        module = (f"---- MODULE M ----\nEXTENDS Integers, FiniteSets, Sequences\n{decls}"
                  f"Keep(a) == a' = a\n{init}\n" + "\n".join(acts) + f"\n{nxt}\nStep(k) == IF k = 0 THEN {names[0]} ELSE {names[-1]}\n{universe}\n{props}====\n")
        return module, "\n".join(cfg) + "\n"

    def typed(self, v):
        """That v is in its domain, as Apalache can type it."""
        if self.vars[v] == "seq":
            return self.bound("Len({}) <= 2 /\\ \\A {j} \\in 1..Len({}) : {}[{j}] \\in {{1, 2}}", v, v, v)
        if self.vars[v] == "set":
            return f"{v} \\subseteq {{1, 2}}"
        return f"{v} \\in {self.domain(v)}"

    def action_short(self):
        v = self.rng.choice(list(self.vars))
        return f"{v}' = {self.value(v)} \\/ {self.bool()}"


def live_universe(rng):
    """A model of live_model, with its universe and the modules it uses."""
    module, files = live_model(rng)
    n = re.search(r"Succ == <<(.*)>>", module).group(1).count("{")
    module = module.replace("\n====\n", f"\nU == [s : 1..{n}]\n====\n")
    text, cfg = module.split("====\n")
    return text + "====\n", cfg, files


VERDICT = re.compile(r"^Error: (Invariant (\w+) is violated\.|Deadlock reached\.|Action property (\w+) is violated\.|"
                     r"Temporal propert(?:y (\w+) was|ies (.*) were) violated\.|Assumption .* is false\.)", re.M)


def manyan_trace(out):
    """The states of the behavior Manyan prints, as records, and the state its last goes back to."""
    blocks = re.split(r"^State \d+: ", out, flags=re.M)[1:]
    states, loop = [], None
    for b in blocks:
        head, _, body = b.partition("\n")
        if head.startswith("Stuttering"):
            loop = len(states) - 1
            break
        body = body.split("\n\n")[0]
        back = re.search(r"^Back to state (\d+)", body, re.M)
        body = re.split(r"^(?:Back to state|\d+ states generated)", body, flags=re.M)[0]
        lines = [l for l in body.splitlines() if l.strip()]
        joined, cur = [], ""
        for l in lines:
            if l.startswith("/\\ ") or (not cur and re.match(r"\w+ = ", l)):
                if cur:
                    joined.append(cur)
                cur = l[3:] if l.startswith("/\\ ") else l
            else:
                cur += " " + l.strip()
        if cur:
            joined.append(cur)
        fields = [j.split(" = ", 1) for j in joined]
        states.append("[" + ", ".join(f"{n} |-> {v}" for n, v in fields) + "]")
        if back:
            loop = int(back.group(1)) - 1
            break
    tail = re.search(r"^Back to state (\d+)", out, re.M)
    if loop is None and tail:
        loop = int(tail.group(1)) - 1
    return states, loop


def model_verdict(reference, directory, name, trace=None, options=(), universe="U"):
    command = [reference, "model", *options, f"{name}.tla", f"{name}.cfg", universe] + (["T"] if trace else [])
    if trace:
        (directory / "T").write_text(trace)
    _, out, code, killed = spec_runner.guarded(command, directory, 300, MEMORY)
    if killed:
        return {"skip": f"ref {killed}"}
    if re.match(r"(unknown|undefined|error):", out):
        return {"skip": out.strip()}
    v = {"invariants": {}, "deadlock": None, "properties": {}, "assume": "assume FALSE" in out}
    for line in out.splitlines():
        w = line.split()
        if w[0] in ("states", "init", "depth"):
            v[w[0]] = int(w[1])
        elif w[0] == "invariant":
            v["invariants"][w[1]] = int(w[2])
        elif w[0] == "deadlock":
            v["deadlock"] = int(w[1])
        elif w[0] == "property":
            if w[2] not in ("holds", "violated"):   # unknown: or undefined:, lean/ cannot say
                return {"skip": line.strip()}
            v["properties"][w[1]] = w[2] == "holds"
        elif w[0] == "trace":
            v["trace"] = w[1] == "valid"
    return v


def judge(out, code, ref, reference, directory, name, cfg, length=None, simulated=False, options=(), universe="U"):
    """Why Manyan's verdict is not TLA+'s, or None. length: Manyan checked behaviors of up to that many
    steps; simulated: behaviors drawn at random, so an error may be missed, or found by a longer one."""
    m = VERDICT.search(out)
    states = re.search(r"(\d+) distinct states? found", out)
    depth = re.search(r"The depth of the complete state graph search is (\d+)", out)
    if ref["assume"]:
        return None if m and m.group(0).startswith("Error: Assumption") else "an assumption is FALSE"
    first_inv = min(ref["invariants"].values(), default=None)
    dead = ref["deadlock"]
    # -symbolic reads a deadlock as Apalache does, every behavior stuck, unless the verdict is TLC's.
    apalache = length is not None and not (re.search(r"^(ACTION_)?CONSTRAINT", cfg, re.M) or (
        re.search(r"^PROPERTY", cfg, re.M) and re.search(r"[WS]F_", (directory / f"{name}.tla").read_text())))
    violated = [p for p, h in ref["properties"].items() if not h]
    if m is None:
        if code != 0 or simulated:
            return None   # Manyan refused, as TLC would: not a verdict
        if length is not None:
            within = lambda d: d is not None and d <= length + 1   # a state length steps from an initial one
            # A deadlock lean/ sees may be a step out of the universe, which TypeOK shows a step later.
            if any(map(within, ref["invariants"].values())) or (dead and within(dead + 1) and not apalache):
                return f"no error in behaviors of up to {length} steps, but lean/ has {ref}"
            return None
        if ref["invariants"] or dead or violated:
            return f"no error found, but lean/ has {ref}"
        if not states or int(states.group(1)) != ref["states"]:
            return f"{states and states.group(1)} distinct states, lean/ {ref['states']}"
        if depth and ref["states"] and int(depth.group(1)) != ref["depth"]:   # TLC's is 1 with no state
            return f"depth {depth.group(1)}, lean/ {ref['depth']}"
        return None
    what = m.group(1)
    trace, loop = manyan_trace(out[m.end():])
    if what.startswith("Invariant") and not re.search(rf"^INVARIANT {m.group(2)}$", cfg, re.M):
        what = "Action property"   # TLC reports a violated []P, or a LET's, as an invariant
    if what.startswith("Invariant"):
        inv = m.group(2)
        if inv == "TypeOK":
            return None   # a behavior leaves the universe: lean/ cannot say
        if inv not in ref["invariants"]:
            return f"{inv} violated, but lean/ has it hold"
        if len(trace) < ref["invariants"][inv] or (len(trace) != first_inv and not simulated):
            return f"a trace of {len(trace)} states, lean/ a violation at depth {first_inv}"
        if dead is not None and dead < len(trace) - 1 and not simulated:
            return f"an invariant violated at depth {len(trace)}, but lean/ has a deadlock at {dead}"
        check = f"invariant {inv}"
    elif what.startswith("Deadlock") and simulated and re.search(r"^(ACTION_)?CONSTRAINT", cfg, re.M):
        check = "stuck"   # TLC's simulator stops where no next state is in the constraints
    elif what.startswith("Deadlock"):
        if dead is None:
            return "a deadlock, but lean/ has none"
        if len(trace) != dead and not ((apalache or simulated) and len(trace) > dead):
            return f"a deadlock after {len(trace)} states, lean/ at depth {dead}"
        if first_inv is not None and first_inv <= dead and not simulated:
            return f"a deadlock at depth {dead}, but lean/ has an invariant violated at {first_inv}"
        check = "deadlock"
    elif what.startswith("Assumption"):
        return "an assumption FALSE, but lean/ has them hold"
    else:
        names = [n for n in (m.group(2), m.group(3), m.group(4)) if n] or [n.strip() for n in (m.group(5) or "").split(",") if n.strip()]
        kind = "safety" if what.startswith("Action") else "property"
        # TLC checks a state's invariants and safety properties as it finds it, deadlock as it expands it,
        # and temporal properties once the graph is complete.
        before = len(trace) if kind == "safety" else float("inf")
        # lean/ explores the universe alone: an ENABLED there sees no step out of it, so an invariant
        # that uses one may fail where TLA+'s holds, as a deadlock may.
        text = (Path(directory) / f"{name}.tla").read_text()
        first_inv = min((d for n, d in ref["invariants"].items()
                         if not re.search(rf"^{n} ==.*\bENABLED\b", text, re.M)), default=None)
        if not simulated and ((first_inv or before) < before or (not apalache and (dead or before) < before - 1)):
            return f"a violation of a property, but lean/ has another first: {ref}"
        if not violated:
            return f"{what}, but lean/ has every property hold"
        check = f"{kind} {(set(names) & set(violated) or set(violated)).pop()}"
    text = check + "\n" + "\n".join(trace) + "\n" + (f"loop {loop}\n" if loop is not None and check.startswith("property") else "")
    validated = model_verdict(reference, directory, name, text, options, universe)
    if validated.get("trace") is not True:
        return f"Manyan's trace is not a behavior that shows it: {validated}\n{text}"
    return None


def models(engine, reference, runs, seed, symbolic=False, simulate=False, keep=None):
    """keep: a directory to copy each failing model into, with the options Manyan ran with."""
    rng = random.Random(seed)
    failed = refused = slow = 0
    skips = []
    for i in range(runs):
        if symbolic:
            module, cfg, files = Machine(rng, symbolic=True).model() + ({},)
        else:
            module, cfg, files = live_universe(rng) if i % 2 else Machine(rng).model() + ({},)
        name = re.search(r"MODULE (\w+)", module).group(1)
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            for f, text in files.items():
                (directory / f).write_text(text)
            (directory / f"{name}.tla").write_text(module)
            (directory / f"{name}.cfg").write_text(cfg)
            ref_v = model_verdict(reference, directory, name)
            if "skip" in ref_v:
                skips.append(ref_v["skip"])
                continue
            length = rng.randint(1, 8) if symbolic else None
            options = (["-symbolic", "-length", str(length)] if symbolic else
                       ["-simulate", "num=20", "-depth", str(rng.randint(1, 10)), "-seed", str(rng.randrange(1 << 30))]
                       if simulate else ["-workers", "4"] if rng.random() < 0.3 else [])
            _, out, code, killed = spec_runner.guarded(engine + options + ["-config", f"{name}.cfg", name],
                                                       directory, 30 if symbolic else 120, MEMORY)
            if killed and symbolic and killed.endswith(" s"):
                slow += 1   # counted, not failed
                continue
            if killed:
                print(f"FAIL manyan {killed}\n{module}{cfg}")
                failed += 1
                continue
            if code not in (0, 10, 11, 12, 13):
                refused += 1
            why = judge(out, code, ref_v, reference, directory, name, cfg, length, simulate)
        if why:
            failed += 1
            print(f"FAIL {why}\n{module}{cfg}--- manyan {' '.join(options)}\n{out}")
            if keep:
                kept = Path(keep) / f"{seed}-{i}"
                kept.mkdir(parents=True, exist_ok=True)
                for f, text in {f"{name}.tla": module, f"{name}.cfg": cfg, "options": " ".join(options) + "\n", **files}.items():
                    (kept / f).write_text(text)
    print(f"{runs - failed - len(skips) - slow}/{runs} random models have TLA+'s verdict by lean/, "
          f"{failed} another; left out {left_out(skips)}; {refused} refused by manyan" +
          (f", {slow} too slow" if symbolic else ""))
    return failed


def diff_model(rng):
    """Small state-machine specs covering action errors, CONSTANT errors, SYMMETRY+V_LAMBDA, and TLCSet."""
    kind_id = rng.randrange(5)
    if kind_id == 0:
        # An action-level error, applied at once or kept in the next state's value (exit 75 vs 255)
        k = rng.choice([0, 1, 2, 3])
        bad = rng.choice([f"<<1, 2>>[{k}]", "Head(<<>>)", "CHOOSE i \\in {} : TRUE", "1 \\div 0"])
        body = rng.choice([
            f"x' = [i \\in {{1, 2}} |-> (i + x) % 3][{k}]",
            f"x' = [[i \\in {{1, 2}} |-> i] EXCEPT ![{k}] = x][1]",
            f"x' = [i \\in {{1, 2}} |-> [j \\in {{1, 2}} |-> i + j]][{k}][1]",
            f"x' = {bad}",
            f"x' = [r \\in {{1}} |-> {bad}]",
            f"x' = <<[r \\in {{1}} |-> {bad}]>>",
            f"x' = [a |-> [r \\in {{1}} |-> {bad}]]",
        ])
        return (
            f"---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\nNext == {body}\n====\n"
            "INIT Init\nNEXT Next\n"
        )
    if kind_id == 1:
        # CONSTANT evaluation error (tests EvalState / keep_lazy leak into Init/Next/replay)
        bad = rng.choice(["<<1>>[2]", "[i \\in {1} |-> i][0]", "1 \\div 0", "[i \\in {1} |-> 1 \\div 0][1]"])
        return (
            "---- MODULE M ----\nEXTENDS Integers, TLCExt\n"
            f"C == {bad}\nVARIABLE x\n"
            f"Init == x = {rng.choice(['[i \\in {1, 2} |-> i]', 'C'])}\n"
            "Next == x' = x\n====\nINIT Init\nNEXT Next\n"
        )
    if kind_id == 2:
        # SYMMETRY over V_LAMBDA / sets of functions
        val = rng.choice([
            "[p \\in S |-> p]",
            "[p \\in S |-> IF p = a THEN 1 ELSE 0]",
            "{[p \\in S |-> p]}",
            "[[p \\in S |-> 0] EXCEPT ![a] = 1]",
        ])
        return (
            "---- MODULE M ----\nEXTENDS Integers, FiniteSets\nCONSTANT S\nVARIABLE x\n"
            "Sym == Permutations(S)\n"
            f"Init == \\E a \\in S : x = {val}\n"
            "Next == x' = x\n====\n"
            "CONSTANT S = {s1, s2}\nSYMMETRY Sym\nINIT Init\nNEXT Next\n"
        )
    if kind_id == 3:
        # Nested EXCEPT with @ in Init/Next + invariant
        return (
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE f\n"
            "Init == f = [i \\in {1, 2} |-> [j \\in {1, 2} |-> i + j]]\n"
            f"Next == f' = [f EXCEPT ![{rng.choice([1, 2])}] = LET old == @ IN [old EXCEPT ![{rng.choice([1, 2])}] = (@ + 1) % 3]]\n"
            "Inv == f[1][1] < 3\n====\nINIT Init\nNEXT Next\nINVARIANT Inv\n"
        )
    # TLCSet/TLCGet register across states (also checks workers=4 fallback)
    return (
        "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\n"
        "Init == x = 0 /\\ TLCSet(1, 0)\n"
        "Next == x < 3 /\\ x' = x + 1 /\\ TLCSet(1, TLCGet(1) + 1)\n"
        "Inv == x <= 3\n====\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"
    )


def diff(engine, tlc, runs, seed):
    rng = random.Random(seed)
    tlc_cmd = tlc.split() + ["-workers", "1"]
    failed = 0
    size = 25
    for b in range(0, runs, size):
        exprs = [Gen(rng).any() for _ in range(min(size, runs - b))]
        meta = ["-metadir", spec_runner.metadir()]
        if batch_output(engine, exprs) == batch_output(tlc_cmd + meta, exprs):
            continue
        for e in exprs:
            meta = ["-metadir", spec_runner.metadir()]
            mine, theirs = batch_output(engine, [e]), batch_output(tlc_cmd + meta, [e])
            if mine != theirs:
                failed += 1
                print(f"FAIL {e}\n--- manyan\n{mine}--- TLC\n{theirs}")
                break
    model_runs = max(10, runs // 10)
    for _ in range(model_runs):
        model = diff_model(rng)
        workers = rng.choice([[], ["-workers", "4"]])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "M.tla"
            path.write_text(model)
            ours = spec_runner.run(engine + workers, path, MEMORY)
            theirs = spec_runner.run(spec_runner.oracle_command(tlc), path, MEMORY)
        if ours != theirs:
            failed += 1
            print(f"FAIL model {' '.join(workers)}\n{model}--- manyan\n{ours}--- TLC\n{theirs}")
    total = runs + model_runs
    print(f"{total - failed}/{total} random expressions & models printed as TLC prints them")
    return failed


def spec_models():
    """The models of tests/spec that run without options, where TLC's verdict is right."""
    models = sorted((ROOT / "tests/spec").rglob("*.tla"))
    return [p for p in models if ".files" not in str(p) and not spec_runner.options(p) and not spec_runner.semantic(p)
            and re.search(r"^\s*(INIT|SPECIFICATION)\b", p.read_text(), flags=re.M)]


def sim(engine, tlc, runs, seed, reference=None):
    """reference: SEM, to judge a counterexample to a temporal property the
    engine prints otherwise than TLC (docs/manual.md): a fair behavior that
    violates it is no failure."""
    rng = random.Random(seed)
    models = spec_models()
    failed = confirmed = 0
    for _ in range(runs):
        path = rng.choice(models)
        # TLC's worker runs on past an error until stopped: what it then prints, or counts, races.
        num = 1 if re.search(r"Print|PickSuccessor|_POSSIBLE", path.read_text()) else rng.randint(1, 5)
        options = [rng.choice(["-simulate", "-generate"]), f"num={num}", "-depth", str(rng.randint(1, 30)),
                   "-seed", str(rng.randint(0, 999))] + ["-continue"] * (rng.random() < 0.3)
        options += [o for o in ["-difftrace", "-nowarning"] if rng.random() < 0.3]
        dump = rng.choice([[], [], [], ["-dumpTrace", "json", "trace.json"], ["-dumpTrace", "tla", "trace.tla"]])
        # TLC's trace modules use CommunityModules: a test's own shorter copy of one,
        # beside it, fails TLC's parse, which Manyan, needing none, does not (docs/manual.md).
        options += [] if dump[1:2] == ["tla"] and path.with_suffix(".files").is_dir() else dump
        ours = spec_runner.run(engine + options, path, MEMORY)
        theirs = spec_runner.run(spec_runner.oracle_command(tlc) + options, path, MEMORY)
        # A temporal property's counterexample differs, and is reported, where its
        # lasso leaves the behavior: TLC prints the behavior's first states instead,
        # which may not be a behavior (docs/manual.md).
        if differs(ours, theirs) and reference and fair_lasso(reference, path, ours, theirs):
            confirmed += 1
        elif differs(ours, theirs):
            failed += 1
            print(f"DIFF {path.relative_to(ROOT)} {' '.join(options)}\n--- engine\n{ours}--- TLC\n{theirs}")
    print(f"{runs - failed}/{runs} simulations printed what TLC prints"
          + (f", {confirmed} of them a counterexample other than TLC's, by lean/ fair and violating" if reference else ""))
    return failed


def fair_lasso(reference, path, ours, theirs):
    """Whether both violate the same temporal property, and SEM reads the
    engine's counterexample as a fair behavior that violates it. TLC names
    none where its lasso violates none (LiveCheck's post-hoc attribution)."""
    m = re.search(r"^Error: Temporal property (\S+) was violated", ours, re.M)
    if not m or (m.group(0) not in theirs and "Error: Temporal properties were violated." not in theirs):
        return False
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        spec_runner.stage(path, d)
        (d / "out.txt").write_text(ours)
        verdict, lines = read_back(reference, d, "out.txt", {"behavior", f"property {m.group(1)} violated"}, path.stem)
    # fair, where the specification asks for fairness at all
    return verdict == "agree" and all(line == "fair yes" for line in lines if line.startswith("fair"))


def options_differ(engine, tlc):
    """How the engine takes TLC's options otherwise than TLC: an option TLC's
    -help lists that the engine does not take, and docs/manual.md's
    Limitations do not name; or one given "" or "x" that one checks a model
    with and the other refuses."""
    usage = re.sub(r"\x1b\[[0-9;]*m", "", subprocess.run(tlc.split() + ["-help"], capture_output=True, text=True).stdout)
    manual = (ROOT / "docs/manual.md").read_text()
    left_out = manual[manual.index("## Limitations"):]
    found = []
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        (directory / "M.tla").write_text("---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n")
        (directory / "M.cfg").write_text("INIT Init\nNEXT Next\n")

        def checks(command):
            _, out, _, _ = spec_runner.guarded(command + ["M"], directory, 60, MEMORY)
            return "distinct state" in out

        for o in sorted(set(re.findall(r"^\s+(-\w+)", usage, re.M))):
            if f"`{o}`" in left_out:
                continue
            refused = subprocess.run(engine + [o, "1", "1", "1"], cwd=directory, capture_output=True, text=True).stderr
            if f"unknown option {o}\n" in refused:
                found.append(f"{o}: TLC takes it; the engine does not, and the manual's Limitations do not say why")
                continue
            if not re.search(rf"\[{o} \w+\]", usage):   # an option of one argument
                continue
            for value in ["", "x"]:
                ours, theirs = checks(engine + [o, value]), checks(spec_runner.oracle_command(tlc) + [o, value])
                if ours != theirs:
                    found.append(f"{o} {value!r}: {'checked' if ours else 'refused'} by the engine, "
                                 f"{'checked' if theirs else 'refused'} by TLC")
    return found


def checking_options(rng):
    """Random options of model checking, as TLC takes them."""
    options = [o for o in ["-deadlock", "-continue", "-difftrace", "-nowarning", "-view"] if rng.random() < 0.4]
    options += ["-noGenerateSpecTE"] * (rng.random() < 0.2)
    options += ["-metadir", rng.choice(["meta", "a/b/meta"])] * (rng.random() < 0.3) + ["-gzip"] * (rng.random() < 0.2)
    return options + rng.choice([[], [], ["-dump", "states"], ["-dump", "dot", "states"], ["-fp", str(rng.randint(0, 130))],
                                 ["-dumpTrace", "json", "trace.json"], ["-dumpTrace", "tla", "trace.tla"]])


def check(engine, tlc, runs, seed):
    rng = random.Random(seed)
    models = spec_models()
    unknown = options_differ(engine, tlc)
    for o in unknown:
        print(f"OPTION {o}")
    failed = varies = 0
    for _ in range(runs):
        path = rng.choice(models)
        options = checking_options(rng)
        workers = rng.choice([[], ["-workers", "4"]])
        ours = spec_runner.run(engine + workers + options, path, MEMORY)
        theirs = spec_runner.run(spec_runner.oracle_command(tlc) + options, path, MEMORY)
        if not differs(ours, theirs):
            continue
        # What TLC prints otherwise on another run, as a constant it draws at
        # random, Manyan cannot print.
        if differs(theirs, spec_runner.run(spec_runner.oracle_command(tlc) + options, path, MEMORY)):
            varies += 1
            continue
        failed += 1
        print(f"DIFF {path.relative_to(ROOT)} {' '.join(workers + options)}\n--- engine\n{ours}--- TLC\n{theirs}")
    print(f"{runs - failed}/{runs} checks printed what TLC prints" + (f", {varies} of them where TLC varies" if varies else ""))
    return failed + len(unknown)


def nested(rng, atom, depth):
    """A random temporal formula over state predicates, constants, ~, and LET."""
    if depth == 0 or rng.random() < 0.22:
        return f"({atom()})"
    op = rng.choice(["[]", "<>", "~", "LET", "/\\", "\\/", "~>", "=>"])
    if op in ("[]", "<>", "~"):
        return f"({op}{nested(rng, atom, depth - 1)})"
    if op == "LET":
        return f"(LET q{depth} == {nested(rng, atom, depth - 1)} IN q{depth})"
    return f"({nested(rng, atom, depth - 1)} {op} {nested(rng, atom, depth - 1)})"


def live_model(rng):
    """A random state graph under random fairness, with a rich temporal property,
    sometimes an invariant, and now and then an expression TLC cannot evaluate."""
    n = rng.randint(2, 5)
    sets = lambda xs: "{" + ", ".join(map(str, sorted(xs))) + "}"
    some = lambda p: {m for m in range(1, n + 1) if rng.random() < p}
    succ = [some(0.4) for _ in range(n)]
    # Where a check evaluates what it need not, an error tells.
    bad = lambda e, error="Head(<<>>)": error if rng.random() < 0.08 else e
    # as a subscript, an application is parenthesized: _Head(<<>>) is Head's
    subscript = lambda: bad(rng.choice(["s", "s", "G", "TRUE", "FALSE", "BOOLEAN", "STRING"]), "(Head(<<>>))")
    sub = rng.choice(["s", "<<s>>"])   # any other lets s change as it likes
    actions, spec = "", f"Init /\\ [][Next]_{sub}"
    for i in range(rng.randint(0, 2)):
        steps = [{k for k in x if rng.random() < 0.5} for x in succ]
        actions += f"A{i} == s' \\in <<{', '.join(sets(x) for x in steps)}>>[s]\n"
        spec += f" /\\ {rng.choice('WS')}F_{subscript()}(A{i})"

    def atom():
        return bad(rng.choice([
            f"s \\in {sets(some(0.4))}",
            f"(s * 1) \\in {sets(some(0.4))}",
            f"(s + 0) \\in {sets(some(0.4))}",
            f"G[1] \\in {sets(some(0.4))}",
            "TRUE",
            "FALSE",
        ]), "Head(<<>>) = s")

    x, y = atom(), atom()
    # G'[1] is s'; an action that holds on every step leaves a subscript unevaluated.
    a = f"{rng.choice(['s', 'G[1]'])}' \\in {sets(some(rng.choice([0.4, 1])))}"
    psub = subscript()
    fair_prop = f"{rng.choice('WS')}F_{psub}({a})"
    nested_lt = f"((({atom()}) ~> ({atom()})) ~> ({atom()})) ~> ({atom()})"
    ho_prop = f"[]<>(ENABLED Ap(Id, {a}))"
    prop = rng.choice([
        f"<>({x})",
        f"[]<>({x})",
        f"<>[]({x})",
        f"({x}) ~> ({y})",
        f"([]({x})) {rng.choice(['~>', '=>'])} ({y})",
        f"[]({x})",
        f"[]<><<{a}>>_{psub}",
        f"<>[][{a}]_{psub}",
        fair_prop,
        f"[]{fair_prop}",
        f"<>{fair_prop}",
        f"~({fair_prop})",
        f"LET P0 == {nested(rng, atom, 3)} IN P0",
        ho_prop,
        f"Ign(L) ~> []<><<{a}>>_{psub}",
        f"{rng.choice(['Ap(Id, ', 'Ap(LAMBDA q : q, '])}[][{a}]_{psub})",
        nested_lt,
        nested(rng, atom, rng.randint(3, 5)),
    ])
    extra_files = {}
    # G is s, kept in a function built of s and selected so that G' must reach into the next state.
    g = rng.choice(["[t \\in {1} |-> s]", "<<[t \\in {1} |-> s]>>[1]", '[f |-> [t \\in {1} |-> s]]["f"]',
                    "[f |-> [t \\in {1} |-> s]].f", "Head(<<[t \\in {1} |-> s]>>)", "(LET q == [t \\in {1} |-> s] IN q)"])
    extra_defs = f"Id(v) == v\nAp(Op(_), v) == Op(v)\nIgn(P(_)) == FALSE\nL(p) == s\nG == {g}\n"
    if rng.random() < 0.12:
        # INSTANCEs with identical literal names (catches c.inst bugs in tableau), one with a parameter
        extra_files["SubL.tla"] = "---- MODULE SubL ----\nVARIABLE v\nQ == v = 1\nR(w) == v = w\nP == <>Q\n====\n"
        extra_defs += ("I1 == INSTANCE SubL WITH v <- s\nI2 == INSTANCE SubL WITH v <- (IF s = 1 THEN 2 ELSE 1)\n"
                       "I3(k) == INSTANCE SubL WITH v <- (IF s = k THEN 1 ELSE 2)\n")
        prop = rng.choice(["I1!P /\\ I2!P", "I1!P ~> I2!P", "~(I1!P /\\ ~I2!P)",
                           "I3(1)!P /\\ I3(2)!P", "[](I3(s)!Q => <>I3(2)!R(1))", "<>[]~I3(3)!R(s)"])
    inv = rng.random() < 0.3
    model = (
        f"---- MODULE L ----\nEXTENDS Naturals, Sequences\nVARIABLE s\n"
        f"{extra_defs}"
        f"Succ == <<{', '.join(sets(x) for x in succ)}>>\n"
        f"Init == s \\in {sets(some(0.5) or {1})}\nNext == s' \\in Succ[s]\n{actions}"
        f"Spec == {spec}\nP == {prop}\n" + (f"Inv == {atom()}\n" if inv else "") + "====\n"
        "SPECIFICATION Spec\nPROPERTY P\n" + ("INVARIANT Inv\n" if inv else "") + "CHECK_DEADLOCK FALSE\n"
    )
    return model, extra_files


def differs(ours, theirs):
    """Whether the engine printed other than TLC: a TLC run killed past its
    limits, of memory, time or output, prints nothing to compare, nor
    does TLC's NullPointerException where the engine reports what the model
    does instead (docs/manual.md); a simulation's timed progress is not
    compared."""
    killed = re.compile(r"^exit killed$", re.M)   # the files it wrote follow
    if killed.search(theirs):
        return False
    npe = "The exception was a java.lang.NullPointerException"
    if npe in theirs and npe not in ours:
        return False
    return untimed(ours) != untimed(back_into(theirs))


def untimed(out):
    """out without the progress a simulation prints on a timer while it
    runs, as many as the seconds it took: its last, at the end, only."""
    found = list(re.finditer(r"^Progress: \S+ states checked, [^\n]*\n", out, re.M))
    for m in reversed(found[:-1]):
        out = out[:m.start()] + out[m.end():]
    return out


def back_into(tlc):
    """TLC's output with a lasso's cycle back into its first state, i, which
    TLC prints as that state again, then stuttering numbered i + 1, and so
    warns of stuttering, as Manyan prints it: `Back to state i`."""
    m = re.search(r"^State (\d+): (<[^\n]*>)\n((?:[^\n]+\n)+)\nState (\d+): Stuttering\n", tlc, re.M)
    if not m or int(m.group(4)) >= int(m.group(1)):
        return tlc
    first = re.search(rf"^State ({int(m.group(4)) - 1}): [^\n]*\n" + re.escape(m.group(3)) + "\n", tlc[:m.start()], re.M)
    if not first:
        return tlc
    rest = re.sub(r"^Warning: The stuttering counterexample above [^\n]*\n(\(Use the -nowarning option [^\n]*\n)?", "",
                  tlc[m.end():], count=1, flags=re.M)
    return tlc[:m.start()] + f"Back to state {first.group(1)}: {m.group(2)}\n\n" + rest


def live(engine, tlc, runs, seed):
    rng = random.Random(seed)
    failed = 0
    for _ in range(runs):
        model, extra_files = live_model(rng)
        options = checking_options(rng)
        if "-fp" not in options:
            options += ["-fp", str(rng.randrange(131))]   # which orders a state's successors
        workers = rng.choice([[], ["-workers", "4"]])
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            path = directory / "L.tla"
            path.write_text(model)
            if extra_files:
                fdir = path.with_suffix(".files")
                fdir.mkdir()
                for fname, ftext in extra_files.items():
                    (fdir / fname).write_text(ftext)
            ours = spec_runner.run(engine + workers + options, path, MEMORY)
            theirs = spec_runner.run(spec_runner.oracle_command(tlc) + options, path, MEMORY)
        if differs(ours, theirs):
            failed += 1
            print(f"DIFF {' '.join(workers + options)}\n{model}--- engine\n{ours}--- TLC\n{theirs}")
    print(f"{runs - failed}/{runs} liveness checks printed what TLC prints")
    return failed


def fuzz_fmt(engine, runs, seed, sany=None):
    import fmt_runner
    rng = random.Random(seed)
    sany_cmd = shlex.split(sany) if sany else None
    seeds = sorted(
        list((ROOT / "tests/fmt").glob("*.tla"))
        + list((ROOT / "tests/lint").glob("*.tla"))
        + [p for p in (ROOT / "tests/spec").rglob("*.tla") if p.suffixes == [".tla"] and ".files" not in str(p)]
    )
    failed = 0
    for i in range(runs):
        path = rng.choice(seeds)
        text = mutate(path.read_text(), rng)
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            spec_runner.stage(path, directory)
            (directory / path.name).write_text(text)
            try:
                done = subprocess.run(engine + ["-fmt", path.name], cwd=directory, timeout=10,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
            except subprocess.TimeoutExpired:
                failed += 1
                kept = ROOT / ".obj" / f"crash-fmt-{seed}-{i}.tla"
                kept.parent.mkdir(exist_ok=True)
                kept.write_text(text)
                print(f"FAIL fmt {path.relative_to(ROOT)} (timeout), kept as {kept.relative_to(ROOT)}")
                continue
            code, raw = done.returncode, done.stdout
            out = fmt_runner.strip_noise(raw)
            bad = code not in (0, 150) or "runtime error" in raw or "Sanitizer" in raw
            reason = f"exit {code}"
            if not bad and code == 0:
                if fmt_runner.extract_comments(text) != fmt_runner.extract_comments(out):
                    bad, reason = True, "comments changed"
                else:
                    orig_sany_ok = False
                    if sany_cmd:
                        _, _, sc0, sk0 = spec_runner.guarded(sany_cmd + ["-error-codes", path.name], directory, 30, MEMORY, b"")
                        orig_sany_ok = not sk0 and sc0 == 0
                    (directory / path.name).write_text(out)
                    try:
                        done2 = subprocess.run(engine + ["-fmt", path.name], cwd=directory, timeout=10,
                                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
                    except subprocess.TimeoutExpired:
                        bad, reason = True, "timeout on second format"
                    else:
                        out2 = fmt_runner.strip_noise(done2.stdout)
                        if done2.returncode != 0 or out2 != out:
                            bad, reason = True, f"not idempotent (exit {done2.returncode})"
                        elif orig_sany_ok:
                            _, sout, sc1, sk1 = spec_runner.guarded(sany_cmd + ["-error-codes", path.name], directory, 30, MEMORY, b"")
                            if sk1 or sc1 != 0:
                                bad, reason = True, f"formatted output failed SANY ({sk1 or sc1})"
                                raw = sout
            if bad:
                failed += 1
                kept = ROOT / ".obj" / f"crash-fmt-{seed}-{i}.tla"
                kept.parent.mkdir(exist_ok=True)
                kept.write_text(text)
                print(f"FAIL fmt {path.relative_to(ROOT)} ({reason}), kept as {kept.relative_to(ROOT)}")
                print(raw[-1000:])
    print(f"{runs - failed}/{runs} mutated modules formatted cleanly")
    return failed


def lint_case(rng):
    """Generate a tricky TLA+ module exercising SANY grammar, labels, subscripts, INSTANCE, and levels."""
    kind_id = rng.randrange(7)
    if kind_id == 0:
        sub = rng.choice(["TRUE", "FALSE", "BOOLEAN", "STRING", "x", "<<x>>", "1", "{x}", "Id(x)", "Id((x))", "x[1]"])
        form = rng.choice([f"[x' = x]_{sub}", f"<<x' = x>>_{sub}", f"WF_{sub}(x' = x)", f"SF_{sub}(x' = x)"])
        return f"---- MODULE T ----\nVARIABLE x\nId(v) == v\nP == {form}\n====\n", {}
    if kind_id == 1:
        q = rng.choice(["\\A", "\\E"])
        lbl = rng.choice(["l :: {2}", "l(a) :: {2}", "l(a, b) :: {2}"])
        return f"---- MODULE T ----\nP == {q} a \\in {{1}}, b \\in ({lbl}) : a = b\n====\n", {}
    if kind_id == 2:
        rhs = rng.choice(["TRUE", "FALSE", "BOOLEAN", "STRING", "x", "x'", "1 + 2"])
        return (
            "---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\n"
            f"I == INSTANCE Sub WITH c <- {rhs}\nP == I!Q\n====\n",
            {"Sub.tla": "---- MODULE Sub ----\nCONSTANT c\nQ == c\n====\n"},
        )
    if kind_id == 3:
        body = rng.choice(["1", "x", "x'", "[]x"])
        unused = rng.choice(["1", "x", "x'", "[]x"])
        ctx = rng.choice(["x' = x /\\ P", "(P)'", "[]P"])
        return f"---- MODULE T ----\nVARIABLE x\nP == LET u == {unused} IN {body}\nQ == {ctx}\n====\n", {}
    if kind_id == 4:
        # Set filter vs set enumeration with comma
        expr = rng.choice([
            "{a \\in {1, 2} : a = 1}",
            "{a \\in {1, 2}, TRUE}",
            "{a \\in {1, 2}, b \\in {1, 2} : a = b}",
        ])
        return f"---- MODULE T ----\nP == {expr}\n====\n", {}
    if kind_id == 5:
        # Forward RECURSIVE + temporal / higher-order level check
        return (
            "---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\n"
            "RECURSIVE R(_)\n"
            f"P == [](R({rng.choice(['1', 'x'])}) = 0)\n"
            "R(n) == IF n = 0 THEN 0 ELSE R(n - 1)\n====\n",
            {},
        )
    # Higher-order operator level propagation
    ctx = rng.choice(["Op(v)", "(Op(v))'", "ENABLED Op(v)", "[]Op(v)"])
    actual = rng.choice(["1", "x", "x'"])
    fbody = rng.choice(["a", "a'", "ENABLED a"])
    return (
        "---- MODULE T ----\nVARIABLE x\n"
        f"F(a) == {fbody}\n"
        f"Ap(Op(_), v) == {ctx}\n"
        f"P == Ap(F, {actual})\n====\n",
        {},
    )


def fuzz_lint(engine, runs, seed, sany=None):
    import lint_runner
    rng = random.Random(seed)
    sany_cmd = shlex.split(sany) if sany else None
    seeds = sorted(
        list((ROOT / "tests/lint").glob("*.tla"))
        + [p for p in (ROOT / "tests/spec").rglob("*.tla") if p.suffixes == [".tla"] and ".files" not in str(p)]
    )
    failed = 0
    for i in range(runs):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            if sany_cmd and i % 2 == 1:
                text, extra = lint_case(rng)
                name = "T.tla"
                mod = directory / name
                mod.write_text(text)
                if extra:
                    fdir = mod.with_suffix(".files")
                    fdir.mkdir()
                    for fname, ftext in extra.items():
                        (fdir / fname).write_text(ftext)
                label = f"generated-{i}"
            else:
                path = rng.choice(seeds)
                text = mutate(path.read_text(), rng)
                name = path.name
                mod = directory / name
                mod.write_text(text)
                files = path.with_suffix(".files")
                if files.is_dir():
                    import shutil
                    shutil.copytree(files, mod.with_suffix(".files"))
                label = str(path.relative_to(ROOT))
            if sany_cmd:
                ours, out = lint_runner.run(engine, mod, False, MEMORY)
                theirs, sout = lint_runner.run(sany_cmd, mod, True, MEMORY)
                if theirs == "SEMANTIC ERROR\n":   # SANY failed within: only that there is one
                    ours = ours.split("\n", 1)[0] + "\n"
                # A seed whose expected output is the semantics' may be one SANY wrongly refuses to parse.
                differs = ours != theirs and not (theirs == "PARSE ERROR\n" and re.search(r"^\\\* semantics: ", text, flags=re.M))
                bad = differs or "runtime error" in out or "Sanitizer" in out
                if bad:
                    failed += 1
                    kept = ROOT / ".obj" / f"diff-lint-{seed}-{i}.tla"
                    kept.parent.mkdir(exist_ok=True)
                    kept.write_text(text)
                    print(f"DIFF lint {label}, kept as {kept.relative_to(ROOT)}\n--- manyan\n{ours}--- SANY\n{theirs}")
            else:
                run_dir = directory / "run"
                run_dir.mkdir()
                spec_runner.stage(mod, run_dir)
                try:
                    done = subprocess.run(engine + ["-lint", mod.stem], cwd=run_dir, timeout=10,
                                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
                except subprocess.TimeoutExpired:
                    failed += 1
                    kept = ROOT / ".obj" / f"crash-lint-{seed}-{i}.tla"
                    kept.parent.mkdir(exist_ok=True)
                    kept.write_text(text)
                    print(f"FAIL lint {label} timeout, kept as {kept.relative_to(ROOT)}")
                    continue
                code, out = done.returncode, done.stdout
                if code not in (0, 150) or "runtime error" in out or "Sanitizer" in out:
                    failed += 1
                    kept = ROOT / ".obj" / f"crash-lint-{seed}-{i}.tla"
                    kept.parent.mkdir(exist_ok=True)
                    kept.write_text(text)
                    print(f"FAIL lint {label} exit {code}, kept as {kept.relative_to(ROOT)}")
                    print(out[-1000:])
    verb = "matched SANY" if sany_cmd else "linted without crashing"
    print(f"{runs - failed}/{runs} modules {verb}")
    return failed


def fuzz_typecheck(engine, runs, seed):
    rng = random.Random(seed)
    seeds = sorted(
        list((ROOT / "tests/typecheck").rglob("*.tla"))
        + list((ROOT / "tests/symbolic").rglob("*.tla"))
    )
    seeds = [p for p in seeds if p.suffixes == [".tla"] and ".files" not in str(p)]
    failed = 0
    for i in range(runs):
        path = rng.choice(seeds)
        text = mutate(path.read_text(), rng)
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            spec_runner.stage(path, directory)
            (directory / path.name).write_text(text)
            try:
                done = subprocess.run(engine + ["-typecheck", path.stem], cwd=directory, timeout=10,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
            except subprocess.TimeoutExpired:
                failed += 1
                kept = ROOT / ".obj" / f"crash-tc-{seed}-{i}.tla"
                kept.parent.mkdir(exist_ok=True)
                kept.write_text(text)
                print(f"FAIL typecheck {path.relative_to(ROOT)} timeout, kept as {kept.relative_to(ROOT)}")
                continue
            code, out = done.returncode, done.stdout
            if code not in TC_STATUSES or "runtime error" in out or "Sanitizer" in out:
                failed += 1
                kept = ROOT / ".obj" / f"crash-tc-{seed}-{i}.tla"
                kept.parent.mkdir(exist_ok=True)
                kept.write_text(text)
                print(f"FAIL typecheck {path.relative_to(ROOT)} exit {code}, kept as {kept.relative_to(ROOT)}")
                print(out[-1000:])
    print(f"{runs - failed}/{runs} mutated modules typechecked without crashing")
    return failed


def sym_spec(rng):
    """Generate a small typed finite-state spec for differential -symbolic vs explicit checking."""
    mode = rng.choice(["inv", "inv", "deadlock", "live"])
    k = rng.randint(2, 5)
    # Apalache reports deadlock only when every behavior is stuck; keep deadlock specs
    # deterministic so explicit BFS and symbolic BMC agree on the exact deadlock step.
    if mode == "deadlock":
        init_x, init_b, init_s, init_f = "x = 0", "b = FALSE", "s = {}", "f = [i \\in {0, 1} |-> 0]"
        x_next = rng.choice([
            "x' = ((x + 1) % 4)",
            "x' = (IF b THEN (x + 1) % 3 ELSE (x + 1) % 4)",
            "x' = (CASE x = 0 -> 1 [] x = 1 -> 2 [] OTHER -> 3)",
            "x' = (LET d == IF 0 \\in s THEN 1 ELSE 1 IN (x + d) % 4)",
        ])
    else:
        init_x = rng.choice(["x \\in 0..2", "x = 0", "x \\in {0, 1}"])
        init_b = rng.choice(["b \\in BOOLEAN", "b = FALSE", "b = TRUE"])
        init_s = rng.choice(["s = {}", "s = {0}", "s \\in SUBSET {0, 1}"])
        init_f = rng.choice(["f = [i \\in {0, 1} |-> 0]", "f = [i \\in {0, 1} |-> i]"])
        x_next = rng.choice([
            "x' = ((x + 1) % 4)",
            "x' = (IF b THEN (x + 1) % 3 ELSE x)",
            "x' = (CASE x = 0 -> 1 [] x = 1 -> 2 [] OTHER -> 0)",
            "x' = (CHOOSE y \\in {0, 1, 2} : y >= x \\/ y = 0)",
            "x' = (LET d == IF 0 \\in s THEN 1 ELSE 2 IN (x + d) % 4)",
            "x' \\in {y \\in 0..3 : y = x \\/ y = (x + 1) % 4}",
            "x' = (f[x % 2] + 1)",
        ])
    b_next = rng.choice([
        "b' = (~b)",
        "b' = (x \\in s)",
        "b' = (\\E y \\in s : y = x)",
        "b' = (\\A y \\in s : y < 2)",
        "b' = (f[0] = f[1])",
    ])
    s_next = rng.choice([
        "s' = (s \\cup {x % 2})",
        "s' = (s \\ {x % 2})",
        "s' = (IF b THEN {0, 1} \\ s ELSE s)",
        "s' = s",
    ])
    f_next = rng.choice([
        "f' = [f EXCEPT ![x % 2] = (x + 1) % 3]",
        "f' = [f EXCEPT ![0] = IF b THEN 1 ELSE 2]",
        "f' = f",
    ])
    guard = rng.choice(["TRUE", "(x < 3)", "(x < 2 \\/ b)", "(~(x = 2 /\\ b))"]) if mode == "deadlock" else "TRUE"
    inv = rng.choice([
        "x < 3",
        "~(x = 2 /\\ b)",
        "f[0] + f[1] < 3",
        "~(0 \\in s /\\ 1 \\in s /\\ b)",
        "x < 4",
    ])
    prop = rng.choice([
        "<>(x = 2)",
        "[](x < 3)",
        "(x = 0) ~> (x = 2)",
        "[]<>(b)",
    ])
    fair = " /\\ WF_<<x, b, s, f>>(Next)" if mode == "live" and rng.random() < 0.5 else ""
    body = (
        "---- MODULE S ----\nEXTENDS Integers, FiniteSets\n"
        "VARIABLES\n"
        "  \\* @type: Int;\n  x,\n"
        "  \\* @type: Bool;\n  b,\n"
        "  \\* @type: Set(Int);\n  s,\n"
        "  \\* @type: Int -> Int;\n  f\n"
        f"Init == {init_x} /\\ {init_b} /\\ {init_s} /\\ {init_f}\n"
        f"Next == {guard} /\\ {x_next} /\\ {b_next} /\\ {s_next} /\\ {f_next}\n"
        f"Spec == Init /\\ [][Next]_<<x, b, s, f>>{fair}\n"
        f"Inv == {inv}\n"
        f"Prop == {prop}\n====\n"
    )
    if mode == "inv":
        cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"
    elif mode == "deadlock":
        cfg = "INIT Init\nNEXT Next\n"
    else:
        cfg = "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n"
    return mode, k, body + cfg


def explicit_summary(out, code):
    states = len(re.findall(r"^State \d+:", out, flags=re.M))
    if code == 0 and "No error has been found" in out:
        return "ok", 0
    if code == 12 and "is violated" in out:
        return "inv", states or 1
    if code == 11 and "Deadlock reached" in out:
        return "deadlock", states or 1
    if code == 13 and "was violated" in out:
        return "live", states or 1
    return f"other({code})", states


def sym_summary(out, code):
    states = len(re.findall(r"^State \d+:", out, flags=re.M))
    if code == 0 and "No error has been found" in out:
        return "ok", 0
    if code == 12 and "is violated" in out:
        return "inv", states or 1
    if code == 11 and "Deadlock reached" in out:
        return "deadlock", states or 1
    if code == 13 and "was violated" in out:
        return "live", states or 1
    return f"other({code})", states


def fuzz_sym(engine, runs, seed):
    rng = random.Random(seed)
    failed = 0
    for i in range(runs):
        mode, k, text = sym_spec(rng)
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / "S.tla").write_text(text)
            ends = list(re.finditer(r"^====+[ \t]*$", text, flags=re.M))
            (directory / "S.cfg").write_text(text[ends[-1].end():].lstrip("\n") if ends else "")
            _, eout, ecode, ekilled = spec_runner.guarded(engine + ["-config", "S.cfg", "S"], directory, 30, MEMORY, b"")
            sargs = engine + ["-symbolic", "-length", str(k)] + (["-deadlock"] if mode != "deadlock" else []) + ["-config", "S.cfg", "S"]
            _, sout, scode, skilled = spec_runner.guarded(sargs, directory, 30, MEMORY, b"")
        if ekilled or skilled or "runtime error" in sout or "Sanitizer" in sout or "This is a bug" in sout:
            failed += 1
            print(f"FAIL sym#{i} (killed={ekilled}/{skilled} ecode={ecode} scode={scode})\n{text}\n--- sym\n{sout[-1000:]}")
            continue
        ekind, elen = explicit_summary(eout, ecode)
        skind, slen = sym_summary(sout, scode)
        mismatch = False
        if mode in ("inv", "deadlock"):
            # As Apalache: k steps reach a state k steps out, and a deadlock there needs a step more.
            reach = k + 1 if ekind == "inv" else k
            expected_kind = ekind if (ekind != "ok" and elen <= reach) else "ok"
            if skind != expected_kind or (expected_kind != "ok" and slen != elen):
                mismatch = True
        else:
            # For temporal properties: no false positives, and if explicit fails on a tiny graph with k >= 5 no bogus error.
            if skind not in ("ok", "live") or (ekind == "ok" and skind == "live"):
                mismatch = True
        if mismatch:
            failed += 1
            print(f"DIFF sym#{i} mode={mode} k={k}: explicit=({ekind},{elen}) symbolic=({skind},{slen})\n{text}\n--- explicit\n{eout[-800:]}\n--- symbolic\n{sout[-800:]}")
    print(f"{runs - failed}/{runs} symbolic checks agreed with explicit engine")
    return failed


def workers_model(rng):
    nv = rng.randint(2, 3)
    m = rng.choice([12, 20, 30, 40, 60]) if nv == 3 else rng.choice([100, 200, 300, 500])
    vs = ["x", "y", "z"][:nv]
    acts = []
    for i in range(rng.randint(2, 4)):
        v = rng.choice(vs)
        other = rng.choice(vs)
        expr = rng.choice([f"({v} + {rng.randint(1, 3)}) % M", f"({v} + {other}) % M", f"({v} * 2 + 1) % M",
                           f"IF {v} > {other} THEN {other} ELSE {v} + 1", f"({other} + {rng.randint(0, 5)}) % M"])
        guard = rng.choice(["TRUE", f"{other} % {rng.randint(2, 5)} # 0", f"{v} < M - 1", f"{v} # {other}"])
        rest = [w for w in vs if w != v]
        acts.append(f"A{i} == {guard} /\\ {v}' = ({expr}) % M" + (f" /\\ UNCHANGED <<{', '.join(rest)}>>" if rest else ""))
    nacts = len(acts)
    vars_ = f"<<{', '.join(vs)}>>"
    fs = [f"{rng.choice(['WF', 'SF'])}_vars(A{i})" for i in range(nacts) if rng.random() < 0.5] if rng.random() < 0.7 else []
    fair = "".join(" /\\ " + f for f in fs)
    a, b = rng.choice(vs), rng.choice(vs)
    props = [f"[]<>({a} = 0)", f"({a} = 1) ~> ({b} = 2)", f"<>[]({a} # {rng.randint(0, 5)})",
             f"[]<>(ENABLED A0)", f"\\A k \\in 0..2 : ({a} = k) ~> ({a} = k + 1)", f"[]({a} = M - 1 => <>({a} = 0))"]
    p = rng.sample(props, rng.randint(0, 2))
    cfg = "SPECIFICATION Spec\n"
    if p:
        cfg += "PROPERTY " + " ".join(f"P{i}" for i in range(len(p))) + "\n"
    inv = ""
    if rng.random() < 0.4:
        inv = f"Inv == ~({a} = M - {rng.randint(1, 4)} /\\ {b} = {rng.randint(0, 9)})\n"
        cfg += "INVARIANT Inv\n"
    if rng.random() < 0.2:
        inv += f"Con == {a} + {b} < {rng.randint(m // 2, 2 * m)}\n"
        cfg += "CONSTRAINT Con\n"
    if rng.random() < 0.5:
        cfg += "CHECK_DEADLOCK FALSE\n"
    text = ("---- MODULE W ----\nEXTENDS Naturals\n"
            f"M == {m}\nVARIABLES {', '.join(vs)}\nvars == {vars_}\n"
            f"Init == {' /\\ '.join(f'{v} = 0' for v in vs)}\n" + "\n".join(acts) + "\n"
            f"Next == {' \\/ '.join(f'A{i}' for i in range(nacts))}\n"
            f"Spec == Init /\\ [][Next]_vars{fair}\n"
            + "".join(f"P{i} == {q}\n" for i, q in enumerate(p)) + inv + "====\n" + cfg)
    return text


def workers(engine, runs, seed):
    """Random models past the workers' thresholds, with one worker and four."""
    rng = random.Random(seed)
    failed = 0
    for i in range(runs):
        text = workers_model(rng)
        opts = ["-fp", str(rng.randrange(131))]
        opts += rng.choice([[], [], ["-continue"], ["-difftrace"], ["-metadir", "meta", "-fpmem", "1"], ["-deadlock"]])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "W.tla"
            path.write_text(text)
            one = spec_runner.run(engine + opts, path, 1200)
            four = spec_runner.run(engine + ["-workers", "4"] + opts, path, 1200)
        if one != four:
            failed += 1
            print(f"DIFF {i} {' '.join(opts)}\n{text}--- 1\n{one}--- 4\n{four}", flush=True)
    print(f"{runs - failed}/{runs} agreed with one worker and four")
    return failed


LEAVES = ["LA", "LB", "LC"]
POOL = ["H", "G"]   # names LOCAL definitions and the main module share


def closure(parent, m):
    return {m} | (closure(parent, parent[m]) if parent[m] else set())


def module_world(rng):
    """Modules that extend and instantiate each other: LOCAL definitions
    under names the main module also defines, constants substituted by
    instances with and without a name and inside LET, a RECURSIVE that is
    not LOCAL, configuration overrides of one module. Returns the files,
    the configuration, and the expressions the main module prints."""
    files, exports, has_c, parent, let_targets = {}, {}, {}, {}, set()
    for k, name in enumerate(LEAVES):
        parent[name] = rng.choice(LEAVES[:k]) if k and rng.random() < 0.5 else None
        p = parent[name]
        has_c[name] = has_c[p] if p else rng.random() < 0.6
        body = ["EXTENDS Naturals" + (f", {p}" if p else "")]
        if has_c[name] and not p:
            body.append("CONSTANT c")
        exp = list(exports[p]) if p else []
        base = "c" if has_c[name] else str(rng.randrange(1, 5))
        terms = [base] + exp[:2]
        for h in rng.sample(POOL, rng.randrange(0, 3)):
            body.append(f"LOCAL {h} == {rng.choice(terms)} + {rng.randrange(10)}")
            terms.append(h)
        if rng.random() < 0.3:   # LOCAL, yet public: the RECURSIVE that declares it is not LOCAL
            body += [f"RECURSIVE {name}r(_)", f"LOCAL {name}r(n) == IF n = 0 THEN {rng.choice(terms)} ELSE {name}r(n - 1) + 1"]
            exp.append(f"{name}r(2)")
        for j in range(rng.randrange(1, 3)):
            body.append(f"{name}{j} == " + " + ".join(rng.sample(terms, rng.randrange(1, min(3, len(terms)) + 1))))
            exp.append(f"{name}{j}")
        body.append(f"{name}f(x) == x + {rng.choice(terms)}")
        exp.append(f"{name}f(1)")
        if rng.random() < 0.3:   # a LET RECURSIVE using the parameter around it
            body.append(f"{name}R(p) == LET RECURSIVE r(_)\n"
                        f"               r(k) == IF k = 0 THEN p + {rng.choice(terms)} ELSE r(k - 1) + 1\n"
                        f"           IN r({rng.randrange(4)})")
            exp.append(f"{name}R({rng.randrange(1, 9)})")
        if k and rng.random() < 0.5:   # two LET instances under one name
            t = rng.choice(LEAVES[:k])
            let_targets |= closure(parent, t)
            for j in range(2):
                w = f" WITH c <- {rng.choice(['c + 1', '1']) if has_c[name] else rng.randrange(1, 9)}" if has_c[t] else ""
                # not M!D of a D an override may name: TLC ignores the override there,
                # though not in a definition M!E that uses D
                e = rng.choice([x for x in exports[t] if not re.fullmatch(r"L[ABC]0", x)])
                body.append(f"{name}L{j} == LET M == INSTANCE {t}{w} IN M!{e}")
                exp.append(f"{name}L{j}")
            if has_c[t]:   # one whose substitution uses the definition's parameter
                e = rng.choice([x for x in exports[t] if not re.fullmatch(r"L[ABC]0", x)])
                body.append(f"{name}P(p) == LET M == INSTANCE {t} WITH c <- p + 1 IN M!{e}")
                exp.append(f"{name}P({rng.randrange(1, 9)})")
        exports[name] = exp
        files[name] = f"---- MODULE {name} ----\n" + "\n".join(body) + "\n====\n"

    main, prints, cfg, taken, mc = ["EXTENDS Naturals, TLC"], [], [], set(), False
    extended = []
    for m in rng.sample(LEAVES, rng.randrange(0, 3)):
        # not one a LET instances: TLC gives that instance the constant
        # definitions of the module computed with this module's constants
        if not closure(parent, m) & (taken | let_targets):
            taken |= closure(parent, m)
            extended.append(m)
            prints += rng.sample(exports[m], min(2, len(exports[m])))
            mc |= has_c[m]
    if extended:
        main[0] += ", " + ", ".join(extended)
    for m in LEAVES:   # an instance without a name
        if rng.random() < 0.3 and not closure(parent, m) & taken:
            taken |= closure(parent, m)
            main.append(f"INSTANCE {m}" + (f" WITH c <- {rng.randrange(1, 9)}" if has_c[m] else ""))
            prints += rng.sample(exports[m], min(2, len(exports[m])))
    for j in range(rng.randrange(0, 3)):   # instances with names
        m = rng.choice(LEAVES)
        # not of one that extends a module this one extends: TLC evaluates that
        # module's constant definitions once, with this module's constants
        if (closure(parent, m) - {m}) & taken:
            continue
        if has_c[m] and rng.random() < 0.4:   # with a parameter
            main.append(f"I{j}(k) == INSTANCE {m} WITH c <- k + 1")
            prints += [f"I{j}({rng.randrange(1, 9)})!{e}" for e in rng.sample(exports[m], min(2, len(exports[m])))]
            continue
        main.append(f"I{j} == INSTANCE {m}" + (f" WITH c <- {rng.randrange(1, 9)}" if has_c[m] else ""))
        prints += [f"I{j}!{e}" for e in rng.sample(exports[m], min(2, len(exports[m])))]
    for h in POOL:
        if rng.random() < 0.7:
            main.append(f"{h} == {rng.randrange(20, 30)}")
            prints.append(h)
    if mc:
        cfg.append(f"CONSTANT c = {rng.randrange(1, 9)}")
    visible = sorted(taken)
    if visible and rng.random() < 0.4:   # a definition of one module overridden
        m = rng.choice(visible)
        d = f"{m}0"
        if "H" in prints and rng.random() < 0.5:
            cfg.append(f"CONSTANT {d} <- [{m}] H")
        else:
            cfg.append(f"CONSTANT {d} = [{m}] {rng.randrange(40, 50)}")
    if not prints:
        prints = ["0"]
    main.append("ASSUME PrintT(<<" + ", ".join(prints) + ">>)")
    files["M"] = "---- MODULE M ----\n" + "\n".join(main) + "\n====\n"
    return files, "\n".join(cfg) + "\n", prints


def printed(out):
    return next((l for l in out.splitlines() if l.startswith("<<")), None)


def layout_world(rng):
    """A module of four definitions, each a bulleted list of /\\ or \\/ (nested a
    column or two in, parenthesized and followed by an operator, an item on
    two lines), that prints them."""
    bound = []   # the variables of the quantifiers around

    def leaf():
        a, b = rng.choice([rng.randint(0, 3)] + bound), rng.randint(0, 3)
        return rng.choice([f"{a} < {b}", f"{a} = {b}", "TRUE", "FALSE", f"~({a} = {b})", f"{a} \\in {{{b}, 2}}"])

    def junction(col, depth):   # its lines, the first from column col
        op, lines = rng.choice(["/\\", "\\/"]), []
        for k in range(rng.randint(1, 3)):
            pad = "" if k == 0 else " " * col
            if depth < 3 and rng.random() < 0.4:
                gap = rng.choice([1, 1, 2])
                inner = junction(col + 2 + gap, depth + 1)
                lines += [pad + op + " " * gap + inner[0]] + inner[1:]
            elif depth < 3 and rng.random() < 0.2:
                inner = junction(col + 4, depth + 1)
                lines += [pad + op + " (" + inner[0]] + inner[1:]
                lines[-1] += f") {rng.choice(['/\\', '\\/', '=>', '='])} {leaf()}"
            elif rng.random() < 0.2:
                lines.append(pad + op + " " + leaf() + " " + rng.choice(["/\\", "\\/"]))
                lines.append(" " * (col + 3 + rng.randint(0, 2)) + leaf())
            elif depth < 3 and rng.random() < 0.3:   # IF, a quantifier, CASE or LET, over lists
                at = col + 3
                form = rng.choice(["if", "quant", "case", "let"])
                if form == "if":
                    then, other = junction(at + 5, depth + 1), junction(at + 5, depth + 1)
                    lines += [pad + op + f" IF {leaf()}", " " * at + "THEN " + then[0]] + then[1:]
                    lines += [" " * at + "ELSE " + other[0]] + other[1:]
                elif form == "quant":
                    x = f"v{depth}"
                    head = f"{rng.choice(['\\A', '\\E'])} {x} \\in {{0, 1, 2}} : "
                    bound.append(x)
                    body = junction(at + len(head), depth + 1)
                    bound.pop()
                    lines += [pad + op + " " + head + body[0]] + body[1:]
                elif form == "case":
                    head = f"{op} CASE {leaf()} -> "
                    arm = junction(col + len(head), depth + 1)
                    lines += [pad + head + arm[0]] + arm[1:]
                    rest = junction(at + len("[] OTHER -> "), depth + 1)
                    lines += [" " * at + "[] OTHER -> " + rest[0]] + rest[1:]
                else:
                    body = junction(at + 3, depth + 1)
                    lines += [pad + op + f" LET w{depth} == {rng.randint(0, 3)}", " " * at + "IN " + body[0]] + body[1:]
            else:
                tail = rng.choice(["", "", f" {rng.choice(['/\\', '\\/', '=>'])} {leaf()}"])
                lines.append(pad + op + " " + leaf() + tail)
        return lines

    prints = [f"E{k}" for k in range(4)]
    defs = [f"{e} == " + "\n".join(junction(6, 0)) for e in prints]
    main = ["EXTENDS Naturals, TLC"] + defs + ["ASSUME PrintT(<<" + ", ".join(prints) + ">>)"]
    return {"M": "---- MODULE M ----\n" + "\n".join(main) + "\n====\n"}, "", prints


# The infix operators a module may define (Specifying Systems, Table 6), but -
USER_INFIX = ["!!", "##", "$$", "%%", "&&", "(+)", "(-)", "(.)", "(/)", "(\\X)", "**", "++", "--", "-|", "//",
              "::=", ":=", "<:", "=|", "??", "\\approx", "\\asymp", "\\bigcirc", "\\bullet", "\\cong",
              "\\doteq", "\\gg", "\\ll", "\\odot", "\\ominus", "\\oplus", "\\oslash", "\\otimes",
              "\\prec", "\\preceq", "\\propto", "\\sim", "\\simeq", "\\sqcap", "\\sqcup", "\\sqsubset",
              "\\sqsupset", "\\sqsubseteq", "\\sqsupseteq", "\\star", "\\succ", "\\succeq", "\\uplus",
              "\\wr", "^^", "|-", "|=", "||", "&", "$", "|", "\\circ", "...", "=<"]


def notation_world(rng):
    """A module defining a few infix operators of Table 6, each its own
    function of the numbers, that prints chains of them and of + * - \\div
    without parentheses: how they group is their precedence."""
    ops = rng.sample(USER_INFIX, rng.randint(2, 4))
    defs = [f"a {o} b == {rng.randint(2, 5)} * a + b + {k}" for k, o in enumerate(ops)]

    def chain():
        e = str(rng.randint(0, 3))
        for _ in range(rng.randint(2, 3)):
            e += f" {rng.choice(ops + ['+', '*', '-', '\\div'][:rng.randint(3, 4)])} {rng.randint(0, 3)}"
        return e

    prints = ["E0", "E1"]
    main = ["EXTENDS Integers, TLC"] + defs + [f"{e} == {chain()}" for e in prints]
    main.append("ASSUME PrintT(<<" + ", ".join(prints) + ">>)")
    return {"M": "---- MODULE M ----\n" + "\n".join(main) + "\n====\n"}, "", prints


def traces(engine, tlc, reference, runs, seed):
    """Counterexamples whose variable takes random values in turn, as TLC
    prints them, read by SEM as walk says."""
    rng = random.Random(seed)
    values = [v for _, v in valued(engine, standard(rng, runs * 4))]
    values += ['"a\\"b"', '"c\\\\d"', '""', '"t\\te"', '<<"x", {"y"}>>', '[s |-> "q\\"r"]'] * 3
    values += [rng.choice([f"[k \\in 1..{n} |-> [a |-> k, b |-> {{k, -k}}]]", f"{{<<k, \"s\">> : k \\in 1..{n}}}",
                           f"[k \\in {{\"u\", \"v\"}} |-> 1..{n}]", f"SUBSET (1..{n % 5 + 2})"])
               for n in (rng.randint(8, 40) for _ in range(runs // 4))]   # longer than TLC prints on one line
    counts, failed = collections.Counter(), 0
    for _ in range(runs):
        some = rng.sample(values, rng.randint(1, 4))   # with fewer, x keeps its value some steps
        vs = [rng.choice(some) for _ in range(rng.randint(2, 4))]
        module, cfg, want, options = walk(rng, vs, f"FiniteSets{rng.choice(['', ', TLC'])}", "VARIABLES i, x")
        options += rng.choice([[], ["-difftrace"]])
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / "T.tla").write_text(module)
            (d / "T.cfg").write_text(cfg)
            out = subprocess.run(spec_runner.oracle_command(tlc) + options + ["-config", "T.cfg", "T"], cwd=d,
                                 capture_output=True, text=True, timeout=120).stdout
            if not re.search(r"Invariant Inv is violated|Temporal property P was violated", out):
                counts["no trace from TLC"] += 1   # a value TLC cannot compute or print
                continue
            (d / "out.txt").write_text(out)
            verdict, lines = read_back(reference, d, "out.txt", want)
            if verdict == "FAIL":
                failed += 1
                print(f"FAIL\n{module}--- lean/\n{lines}\n--- TLC {' '.join(options)}\n{out}")
            else:
                counts[verdict] += 1
    print(f"{runs - failed}/{runs} random traces TLC prints are read by lean/; "
          + ", ".join(f"{n} {k}" for k, n in counts.items()))
    return failed


def walk(rng, vs, extends, variables, of=None):
    """A module T whose x takes the values vs in turn, as i counts them,
    and its configuration: Inv fails at the last, or a lasso, back to an
    earlier state or stuttering, fails <>(i = n) under weak fairness.
    With what SEM must say of its trace, and the options it needs. of:
    the values' type, in Apalache's syntax, for checkers that want it."""
    n, back = len(vs), rng.randrange(len(vs) - 1)
    lasso = rng.choice([None, None, "back", "stutter"])
    step = f"i' = (IF i = {n - 1} THEN {back} ELSE i + 1)" if lasso == "back" else f"i < {n - 1} /\\ i' = i + 1"
    tup = f"\\* @type: <<Int, {of}>>;\n" if of else ""   # else <<i, x>> may be a sequence
    x = (f"\\* @type: Int => {of};\n" if of else "") + "X(j) == CASE " + " [] ".join(
        f"j = {k} -> {v}" for k, v in enumerate(vs))
    module = (f"---- MODULE T ----\nEXTENDS Integers, Sequences, {extends}\n{variables}\n{x}\n"
              f"Init == i = 0 /\\ x = X(0)\nNext == {step} /\\ x' = X(i')\n"
              f"{tup}vars == <<i, x>>\nSpec == Init /\\ [][Next]_vars /\\ WF_vars(Next)\nInv == i < {n - 1}\nP == <>(i = {n})\n====\n")
    cfg = "SPECIFICATION Spec\n" + ("PROPERTY P\n" if lasso else "INVARIANT Inv\n")
    want = ({"behavior", f"loop {back + 1 if lasso == 'back' else n}", "fair yes", "property P violated"}
            if lasso else {"behavior", f"invariant Inv {n}"})
    return module, cfg, want, ["-deadlock"] if lasso == "stutter" else []


def read_back(reference, d, trace, want, name="T"):
    """SEM's reading of the trace of name (T) in d: "agree" if it says each line
    of want (as far as its first three words); "left out" if unknown to
    SEM. The checker made the trace: undefined is as wrong as another."""
    try:
        lines = subprocess.run([reference, "trace", f"{name}.tla", f"{name}.cfg", trace], cwd=d, capture_output=True,
                               text=True, timeout=120).stdout.strip().split("\n")
    except subprocess.TimeoutExpired:
        return "left out", "over 120 s"
    if want <= {" ".join(line.split()[:3]) for line in lines}:
        return "agree", lines
    if any(line.startswith("unknown") for line in lines):
        return "left out", lines
    return "FAIL", "\n".join(lines)


def typed(rng, depth=0):
    """A random type in Apalache's syntax, and a generator of its values."""
    kinds = ["Int", "Str", "Bool"] + (["Set", "Seq", "Tup", "Fun", "Rec"] if depth < 2 else [])
    k = rng.choice(kinds)
    if k == "Int":
        return k, lambda: str(rng.randint(-5, 20))
    if k == "Str":
        return k, lambda: rng.choice(['"s"', '""', '"a\\"b"', '"c\\\\d"', '"x y"'])
    if k == "Bool":
        return k, lambda: rng.choice(["TRUE", "FALSE"])
    if k in ("Set", "Seq"):
        t, v = typed(rng, depth + 1)
        o, c = ("{", "}") if k == "Set" else ("<<", ">>")
        return f"{k}({t})", lambda: o + ", ".join(v() for _ in range(rng.randint(k == "Seq", 3))) + c
    if k == "Tup":
        ts = [typed(rng, depth + 1) for _ in range(rng.randint(2, 3))]
        return "<<" + ", ".join(t for t, _ in ts) + ">>", lambda: "<<" + ", ".join(v() for _, v in ts) + ">>"
    if k == "Fun":
        (a, va), (b, vb) = typed(rng, 2), typed(rng, depth + 1)
        return (f"({a} -> {b})",
                lambda: f"[k{depth} \\in {{{', '.join(va() for _ in range(rng.randint(1, 3)))}}} |-> {vb()}]")
    fs = [(f, typed(rng, depth + 1)) for f in rng.sample("abc", rng.randint(1, 3))]
    return ("{ " + ", ".join(f"{f}: {t}" for f, (t, _) in fs) + " }",
            lambda: "[" + ", ".join(f"{f} |-> {v()}" for f, (_, v) in fs) + "]")


def itf(engine, reference, runs, seed):
    """Counterexamples whose variable, of a random type, takes random
    values in turn, as manyan -symbolic -run-dir writes them in ITF, read
    by SEM as walk says."""
    rng = random.Random(seed)
    counts, failed = collections.Counter(), 0
    for _ in range(runs):
        t, value = typed(rng)
        vs = [value() for _ in range(rng.randint(2, 4))]
        module, cfg, want, options = walk(rng, vs, "FiniteSets",
                                          f"VARIABLES\n    \\* @type: Int;\n    i,\n    \\* @type: {t};\n    x", t)
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / "T.tla").write_text(module)
            (d / "T.cfg").write_text(cfg)
            _, out, _, killed = spec_runner.guarded(engine + options + ["-symbolic", "-length", str(len(vs) + 1),
                                                    "-run-dir", "run", "-config", "T.cfg", "T.tla"], d, 120, MEMORY)
            found = sorted((d / "run").rglob("*.itf.json")) if (d / "run").is_dir() else []
            if killed or not found:
                failed += 1
                print(f"FAIL manyan wrote no ITF {killed or ''}\n{module}--- manyan\n{out}")
                continue
            verdict, lines = read_back(reference, d, str(found[0]), want)
            if verdict == "FAIL":
                failed += 1
                print(f"FAIL\n{module}--- lean/\n{lines}\n--- ITF\n{found[0].read_text()}")
            else:
                counts[verdict] += 1
    print(f"{runs - failed}/{runs} random ITF traces manyan writes are read by lean/; "
          + ", ".join(f"{n} {k}" for k, n in counts.items()))
    return failed


def validate(engine, reference, runs, seed):
    """Behaviors manyan's simulator walks in a random Machine, written in
    ITF, half of them changed (a value, two states swapped, one repeated,
    or cut short), half of them naming only some variables in each state:
    -validateTrace and `SEM validate` (lean/Manyanlib/Ref/Validate.lean, proved) agree
    whether one is a behavior, and if not, at which state it stops."""
    rng = random.Random(seed)
    counts, failed = collections.Counter(), 0
    for _ in range(runs):
        m = Machine(rng)
        module, cfg = m.model()
        k = rng.randint(2, 6)
        module = module.replace("Sequences\n", "Sequences, TLC\n", 1).replace(
            "\n====\n", f'\nLvl == TLCGet("level") < {k}\n====\n')
        kept = "".join(line + "\n" for line in cfg.splitlines()
                       if line.split()[0] in ("INIT", "NEXT", "SPECIFICATION", "CONSTANTS"))
        procs = re.search(r"Procs = \{(.*?)\}", cfg).group(1).split(", ")
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / "M.tla").write_text(module)
            (d / "G.cfg").write_text(kept + "INVARIANT Lvl\nCHECK_DEADLOCK TRUE\n")
            (d / "V.cfg").write_text(kept)
            spec_runner.guarded(engine + ["-simulate", "num=1", "-depth", str(k + 1), "-seed", str(rng.randint(0, 999)),
                                          "-dumpTrace", "json", "t.json", "-config", "G.cfg", "M.tla"], d, 120, MEMORY)
            if not (d / "t.json").exists():
                counts["no behavior walked"] += 1
                continue
            states = [itf_state(m, s) for _, s in json.loads((d / "t.json").read_text())["counterexample"]["state"]]
            change = rng.choice([None, None, None, None, "value", "swap", "repeat", "cut"])
            if change == "value":
                i, v = rng.randrange(len(states)), rng.choice(list(m.vars))
                states[i][v] = rng.choice(itf_domain(m, v, procs))
            elif change == "swap" and len(states) > 1:
                i = rng.randrange(len(states) - 1)
                states[i], states[i + 1] = states[i + 1], states[i]
            elif change == "repeat":
                i = rng.randrange(len(states))
                states.insert(i, dict(states[i]))
            elif change == "cut" and len(states) > 1:
                states = states[:rng.randint(1, len(states) - 1)]
            if rng.random() < 0.5:   # what a log shows of each state
                states = [{v: x for v, x in st.items() if rng.random() < 0.6} for st in states]
            (d / "t.itf.json").write_text(json.dumps({"vars": list(m.vars), "states": states}))
            _, out, _, killed = spec_runner.guarded(engine + ["-validateTrace", "t.itf.json", "-config", "V.cfg", "M.tla"],
                                                    d, 120, MEMORY)
            ok = re.search(r"^The trace's (\d+) states are a behavior", out, re.M)
            stop = re.search(r"^Error: No behavior of the specification has the trace's first (\d+) states", out, re.M)
            first = re.search(r"^Error: No initial state of the specification is the trace's first state", out, re.M)
            ours = ("behavior" if ok else f"not a behavior {stop.group(1)}" if stop else "not a behavior 1" if first
                    else None)
            try:
                lines = subprocess.run([reference, "validate", "M.tla", "V.cfg", "t.itf.json"], cwd=d, capture_output=True,
                                       text=True, timeout=120).stdout.split("\n")
            except subprocess.TimeoutExpired:
                lines = ["unknown: over 120 s"]
            theirs = next((line for line in lines if line == "behavior" or line.startswith("not a behavior")), None)
            if theirs is None and any(line.startswith(("unknown", "undefined")) for line in lines):
                counts["left out"] += 1
            elif ours is None or ours != theirs:
                failed += 1
                print(f"FAIL {killed or ''}\n{module}--- V.cfg\n{kept}--- trace\n{json.dumps(states)}\n"
                      f"--- manyan\n{out}--- lean/\n" + "\n".join(lines))
            else:
                counts["agree, " + ("a behavior" if ours == "behavior" else "not one")] += 1
    print(f"{runs - failed}/{runs} random traces -validateTrace and lean/ judge alike; "
          + ", ".join(f"{n} {k}" for k, n in sorted(counts.items())))
    return failed


def mbt(lib, reference, runs, seed):
    """The initial states manyan.mbt's Model gives of a random Machine, and
    the successors it gives of each state it walks to, breadth first: those
    `SEM next` gives of the path to that state (lean/Manyanlib/Ref/Validate.lean, proved).
    LIB is the library manyan.c builds to link, libmanyan."""
    sys.path.insert(0, str(ROOT / "python"))
    import manyan
    from manyan import mbt as mbt_
    manyan.find_manyan_lib = lambda: lib
    rng = random.Random(seed)
    counts, failed = collections.Counter(), 0
    for _ in range(runs):
        m = Machine(rng)
        module, cfg = m.model()
        kept = "".join(line + "\n" for line in cfg.splitlines()
                       if line.split()[0] in ("INIT", "NEXT", "SPECIFICATION", "CONSTANTS"))
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / "M.tla").write_text(module)
            (d / "M.cfg").write_text(kept + "CHECK_DEADLOCK FALSE\n")
            try:
                model = mbt_.Model(str(d / "M.tla"), config=str(d / "M.cfg"))
            except RuntimeError as e:
                counts["not loaded"] += 1
                continue

            def theirs(path):
                (d / "t.itf.json").write_text(json.dumps({"vars": list(m.vars), "states": [mbt_._itf(s) for s in path]}))
                out = subprocess.run([reference, "next", "M.tla", "M.cfg", "t.itf.json"], cwd=d, capture_output=True,
                                     text=True, timeout=120).stdout.strip()
                if out.startswith(("unknown", "undefined", "error")):
                    return out
                return {itf_key(json.loads(line)) for line in out.split("\n") if line}

            frontier, seen, asked, wrong = [([], None)], set(), 0, None
            while frontier and asked < 12 and not wrong:
                path, step = frontier.pop(0)
                try:
                    steps = model.initial() if step is None else model.next(step)
                except ValueError as e:   # as TLC, an error: TLA+ should leave the state's steps open
                    ref = theirs(path)
                    open_ = isinstance(ref, str) and (ref.startswith("undefined") or
                                                      ref.startswith("unknown") and "TLA⁺ leaves open" in ref)
                    counts["an error in mbt, undefined to lean/" if open_ else "an error in mbt, not undefined to lean/"] += 1
                    if not open_:
                        print(f"ERROR in mbt, {ref!r} to lean/: {e}\n{module}--- after\n{path}")
                    break
                ours = {itf_key(mbt_._itf(s.state)): s for s in steps}
                ref = theirs(path)
                asked += 1
                if isinstance(ref, str):
                    counts["left out"] += 1
                    break
                if set(ours) != ref:
                    wrong = (path, sorted(map(repr, set(ours) - ref)), sorted(map(repr, ref - set(ours))))
                    break
                for k, s in ours.items():
                    if k not in seen and len(path) < 3:
                        seen.add(k)
                        frontier.append((path + [s.state], s))
            if wrong:
                failed += 1
                path, only_ours, only_theirs = wrong
                print(f"FAIL\n{module}--- M.cfg\n{kept}--- after\n{path}\n--- only mbt\n{only_ours}\n--- only lean/\n{only_theirs}")
            elif asked:
                counts["agree"] += 1
                counts["states asked of"] += asked
    print(f"{runs - failed}/{runs} random models manyan.mbt and lean/ step alike; "
          + ", ".join(f"{n} {k}" for k, n in sorted(counts.items())))
    return failed


def itf_key(x):
    """A value in ITF, as one value is one key: a sequence, a record and a
    #map each a function, a set its members in order."""
    if isinstance(x, list):
        return ("fcn", tuple(sorted(((i + 1, itf_key(v)) for i, v in enumerate(x)), key=repr)))
    if isinstance(x, dict):
        if "#bigint" in x:
            return int(x["#bigint"])
        if "#set" in x:
            return ("set", tuple(sorted({itf_key(v) for v in x["#set"]}, key=repr)))
        if "#map" in x:
            return ("fcn", tuple(sorted(((itf_key(k), itf_key(v)) for k, v in x["#map"]), key=repr)))
        if "#tup" in x:
            return itf_key(x["#tup"])
        return ("fcn", tuple(sorted(((k, itf_key(v)) for k, v in x.items()), key=repr)))
    return x


def apalache(command, reference, runs, seed):
    """Apalache's verdicts on random Machines typed for it, of behaviors up
    to a random length, judged by lean/: where it finds no invariant
    violated, lean/ has none within that many steps; where it finds one,
    its ITF counterexample is a behavior that violates an invariant first
    at its last state, as early as any behavior does. COMMAND runs
    Apalache's apalache-mc."""
    rng = random.Random(seed)
    counts, failed = collections.Counter(), 0
    for _ in range(runs):
        module, cfg = Machine(rng, symbolic=True).model()
        # Init /\ [][Next]_vars and its fairness reach what Init and Next do
        cfg = cfg.replace("SPECIFICATION Spec", "INIT Init\nNEXT Next")
        kept = "".join(line + "\n" for line in cfg.splitlines()
                       if line.split()[0] in ("INIT", "NEXT", "INVARIANT", "CONSTANTS"))
        k = rng.randint(1, 6)
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / "M.tla").write_text(module)
            (d / "M.cfg").write_text(kept)
            ref = model_verdict(reference, d, "M")
            if "skip" in ref:
                counts["left out by lean/"] += 1
                continue
            _, out, code, killed = spec_runner.guarded(shlex.split(command) + [
                "check", f"--length={k}", "--no-deadlock", "--config=M.cfg", "--run-dir=out", "M.tla"], d, 300, MEMORY)
            first = min(ref["invariants"].values(), default=None)
            why = None
            if killed:
                counts[f"Apalache {killed}"] += 1
            elif code == 0 and re.search(r"The outcome is: (NoError|ExecutionsTooShort)", out):   # the latter: every behavior stops sooner
                if first is not None and first <= k + 1:   # a state k steps from an initial one
                    why = f"no invariant violated in {k} steps, but lean/ has {ref['invariants']}"
                else:
                    counts["agree, no error"] += 1
            elif code == 12 and "The outcome is: Error" in out:
                itf = d / "out" / "violation1.itf.json"
                n = len(json.loads(itf.read_text())["states"])
                lines = subprocess.run([reference, "trace", "M.tla", "M.cfg", str(itf)], cwd=d, capture_output=True,
                                       text=True, timeout=300).stdout.split("\n")
                violated = {w[1]: int(w[2]) for w in map(str.split, lines) if w[:1] == ["invariant"] and w[2].isdigit()}
                if any(line.startswith(("unknown", "undefined")) for line in lines):
                    counts["left out by lean/"] += 1
                elif "behavior" not in lines:
                    why = f"Apalache's counterexample is not a behavior: {lines}"
                elif n not in violated.values():
                    why = f"Apalache's counterexample violates no invariant at its last state, {n}: {lines}"
                elif "TypeOK" in violated:
                    counts["leaves the universe"] += 1   # lean/ explores only the universe's states
                elif n > k + 1 or n != first:
                    why = f"a counterexample of {n} states in {k} steps, but lean/ has one of {first}"
                else:
                    counts["agree, an error"] += 1
            elif re.search(r"unsupported expression|This is a known issue", out):
                counts["Apalache refuses"] += 1   # ENABLED, 1..Len(s)
            else:
                why = f"Apalache exits {code}"
            if why:
                failed += 1
                print(f"FAIL {why}\n{module}--- M.cfg, --length={k}\n{kept}--- Apalache\n{out[-1500:]}")
    print(f"{runs - failed}/{runs} random models' Apalache verdicts are TLA+'s by lean/; "
          + ", ".join(f"{n} {k}" for k, n in sorted(counts.items())))
    return failed


def itf_state(m, state):
    """A state -dumpTrace json writes, in ITF: a set is an array there."""
    return {v: {"#set": state[v]} if m.vars[v] == "set" else state[v] for v in m.vars}


def itf_domain(m, v, procs):
    """The values of v's type in ITF."""
    return {"int": list(range(m.k[v])), "bool": [True, False],
            "set": [{"#set": s} for s in ([], [1], [2], [1, 2])],
            "fcn": [[a, b] for a in (0, 1) for b in (0, 1)],
            "rec": [{"a": a, "b": b} for a in (0, 1) for b in (True, False)],
            "seq": [[], [1], [2], [1, 1], [1, 2], [2, 1], [2, 2]], "proc": procs}[m.vars[v]]


def config_world(rng):
    """A module of constants and a configuration that gives them values as
    people write it: numbers, strings, Booleans, model values, sets of one
    kind of them; F(1) = 2 rows; F <- G; D <- K for a constant K; sections
    CONSTANT and CONSTANTS, comments of both kinds, spaces or none around =.
    It prints each constant whose value has no model value, and what the
    others make. (TLC's configuration has no negative numbers.)"""
    consts, cfg, prints, defs, given = [], [], [], [], {}

    def value(kind=None):
        k = kind or rng.choice(["int", "str", "mv", "set", "bool"])
        if k == "int":
            return str(rng.randint(0, 9))
        if k == "str":
            return '"' + rng.choice(["", "x", "a b"]) + '"'
        if k == "mv":
            return rng.choice(["a", "b", "c"])
        if k == "bool":
            return rng.choice(["TRUE", "FALSE"])
        of = rng.choice(["int", "str", "mv"])
        return "{" + ", ".join(value(of) for _ in range(rng.randint(0, 3))) + "}"

    for k in range(rng.randint(2, 4)):
        consts.append(f"K{k}")
        given[f"K{k}"] = value()
        cfg.append(f"K{k}{rng.choice([' = ', '=', ' =  '])}{given[f'K{k}']}")
    if rng.random() < 0.5:   # an operator constant given rows, or a definition
        consts.append("F(_)")
        if rng.random() < 0.5:
            cfg += [f"F({i}) = {rng.randint(0, 9)}" for i in range(rng.randint(1, 3))]
            prints.append("F(0)")
        else:
            defs.append("G(x) == x * 7")
            cfg.append("F <- G")
            prints.append("F(3)")
    if rng.random() < 0.4:   # a definition replaced by a constant
        defs.append("D == 1")
        consts.append("Kd")
        cfg += ["Kd = 5", "D <- Kd"]
        prints.append("D")
    for c in (c for c in consts if c[1:].isdigit()):
        if not re.search(r"\b[abc]\b", given[c].replace('"a b"', "")):
            prints.append(c)
        prints.append(rng.choice([f"{c} = {c}", f"{{{c}}} = {{{c}, {c}}}", f"<<{c}, 1>>[2]", f"<<{c}>> # <<>>"]))
    lines = []
    for i, line in enumerate(cfg):
        if i == 0 or rng.random() < 0.3:
            lines.append(rng.choice(["CONSTANT", "CONSTANTS"]) + rng.choice(["", " \\* the constants"]))
        lines.append("  " + line + rng.choice(["", "", " \\* a comment", " (* and another *)"]))
    main = ["EXTENDS Integers, FiniteSets, TLC", "CONSTANT " + ", ".join(consts)] + defs
    main.append("ASSUME PrintT(<<" + ", ".join(prints) + ">>)")
    return {"M": "---- MODULE M ----\n" + "\n".join(main) + "\n====\n"}, "\n".join(lines) + "\n", prints


def modules(engine, tlc, reference, runs, seed, keep=None, world=module_world, kind="module"):
    rng = random.Random(seed)
    counts = {"agree": 0, "rejected by SANY": 0, "left out": 0}
    failed = 0
    for _ in range(runs):
        files, cfg, prints = world(rng)
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            for n, t in files.items():
                (d / f"{n}.tla").write_text(t)
            (d / "M.cfg").write_text(cfg)
            run = lambda cmd: subprocess.run(cmd, cwd=d, capture_output=True, text=True, timeout=120).stdout
            theirs = printed(run(spec_runner.oracle_command(tlc) + ["-config", "M.cfg", "M"]))
            if theirs is None:
                counts["rejected by SANY"] += 1
                continue
            ours = printed(run(engine + ["-config", "M.cfg", "M.tla"]))
            (d / "M.tla").write_text(files["M"].replace("ASSUME PrintT(<<" + ", ".join(prints) + ">>)",
                                                         "ASSUME <<" + ", ".join(prints) + ">> = " + theirs))
            verdict = run([reference, "model", "M.tla", "M.cfg"]).strip()
            bad = []
            if ours != theirs:
                bad.append(f"manyan prints {ours}")
            if verdict == "assume FALSE":
                bad.append("ref: assume FALSE")
            elif verdict != "assumptions hold":
                counts["left out"] += 1
            if bad:
                failed += 1
                print(f"FAIL ({'; '.join(bad)}), TLC prints {theirs}")
                for n, t in files.items():
                    print(t, end="")
                print(cfg)
                if keep:
                    k = Path(keep) / f"{kind}{seed}_{failed}"
                    k.mkdir(parents=True, exist_ok=True)
                    for n, t in files.items():
                        (k / f"{n}.tla").write_text(t)
                    (k / "M.cfg").write_text(cfg)
            elif verdict == "assumptions hold":
                counts["agree"] += 1
    print(f"{runs - failed}/{runs} random {kind} worlds print as TLC prints them, by manyan and by lean/; "
          + ", ".join(f"{n} {k}" for k, n in counts.items()))
    return failed


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["crash", "fmt", "lint", "typecheck", "sym", "workers", "diff", "sim", "check", "live", "prove", "sem", "grid", "model", "modules", "layout", "notation", "config", "traces", "itf", "validate", "mbt", "apalache"])
    parser.add_argument("engine")
    parser.add_argument("--tlc")
    parser.add_argument("--sany")
    parser.add_argument("--tlapm")
    parser.add_argument("--sem")
    parser.add_argument("--symbolic", action="store_true", help="model: check with -symbolic")
    parser.add_argument("--simulate", action="store_true", help="model: check with -simulate")
    parser.add_argument("--keep", help="model: a directory to keep failing models in")
    parser.add_argument("--runs", type=int, default=200)
    parser.add_argument("--seed", type=int, default=1)
    args = parser.parse_args()
    engine = [str(Path(args.engine).resolve())]
    if args.mode == "crash":
        return 1 if crash(engine, args.runs, args.seed) else 0
    if args.mode == "fmt":
        return 1 if fuzz_fmt(engine, args.runs, args.seed, args.sany) else 0
    if args.mode == "lint":
        return 1 if fuzz_lint(engine, args.runs, args.seed, args.sany) else 0
    if args.mode == "typecheck":
        return 1 if fuzz_typecheck(engine, args.runs, args.seed) else 0
    if args.mode == "sym":
        return 1 if fuzz_sym(engine, args.runs, args.seed) else 0
    if args.mode == "workers":
        return 1 if workers(engine, args.runs, args.seed) else 0
    if args.mode == "prove":
        if not args.tlapm:
            parser.error("prove needs --tlapm")
        return 1 if prove(engine, str(Path(args.tlapm).resolve()), args.runs, args.seed) else 0
    if args.mode == "itf":
        if not args.sem:
            parser.error("itf needs --sem")
        return 1 if itf(engine, str(Path(args.sem).resolve()), args.runs, args.seed) else 0
    if args.mode == "apalache":
        if not args.sem:
            parser.error("apalache needs --sem")
        return 1 if apalache(args.engine, str(Path(args.sem).resolve()), args.runs, args.seed) else 0
    if args.mode == "mbt":
        if not args.sem:
            parser.error("mbt needs --sem")
        return 1 if mbt(str(Path(args.engine).resolve()), str(Path(args.sem).resolve()), args.runs, args.seed) else 0
    if args.mode == "validate":
        if not args.sem:
            parser.error("validate needs --sem")
        return 1 if validate(engine, str(Path(args.sem).resolve()), args.runs, args.seed) else 0
    if args.mode == "traces":
        if not (args.tlc and args.sem):
            parser.error("traces needs --tlc and --sem")
        return 1 if traces(engine, args.tlc, str(Path(args.sem).resolve()), args.runs, args.seed) else 0
    if args.mode in ("modules", "layout", "notation", "config"):
        if not (args.tlc and args.sem):
            parser.error(args.mode + " needs --tlc and --sem")
        world = {"modules": (module_world, "module"), "layout": (layout_world, "layout"),
                 "notation": (notation_world, "notation"), "config": (config_world, "config")}[args.mode]
        return 1 if modules(engine, args.tlc, str(Path(args.sem).resolve()), args.runs, args.seed, args.keep, *world) else 0
    if args.mode == "grid":
        if not (args.tlc and args.sem):
            parser.error("grid needs --tlc and --sem")
        return 1 if grid(engine, args.tlc, str(Path(args.sem).resolve())) else 0
    if args.mode in ("sem", "model"):
        if not args.sem:
            parser.error(args.mode + " needs --sem")
        reference = str(Path(args.sem).resolve())
        if args.mode == "model":
            return 1 if models(engine, reference, args.runs, args.seed, args.symbolic, args.simulate, args.keep) else 0
        return 1 if ref(engine, reference, args.runs, args.seed) else 0
    if not args.tlc:
        parser.error(args.mode + " needs --tlc")
    if args.mode == "sim":
        return 1 if sim(engine, args.tlc, args.runs, args.seed, args.sem and str(Path(args.sem).resolve())) else 0
    return 1 if {"check": check, "live": live, "diff": diff}[args.mode](engine, args.tlc, args.runs, args.seed) else 0


if __name__ == "__main__":
    sys.exit(main())
