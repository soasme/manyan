"""Fuzz the joints: models that force features of the language together, errors
inside them, checked by three referees and minimised where two disagree.

usage: fuzz_joints.py ENGINE --sem SEM --tlc "TLC CMD" [--library DIR] [--runs N] [--seed S] [--jobs J]
                      [--keep DIR] [--only I] [--write DIR]

The referees are ENGINE, SEM (manyan-sem, which decides what a model means)
and TLC (--tlc, the pinned jar, a cross-check). The pairs:

engine/tlc: the engine prints what TLC prints.
engine/sem: `ENGINE -strict` has manyan-sem's verdict.
tlc/sem:    TLC has manyan-sem's verdict. Where `ENGINE -strict` has it and
            the engine prints what TLC does, the difference is -strict's
            (docs/manual.md), counted and not a failure.

Where manyan-sem refuses a model (unknown, undefined, error), or does not
read a feature it uses (VIEW, SYMMETRY, ALIAS), only engine/tlc is compared.
--library is where manyan-sem finds CommunityModules' modules. Model I of
--seed S is the same on every run; --only makes that one. --write DIR writes
the models and checks none (tests/fuzz_coverage.py reads them). --keep DIR
keeps each disagreeing model, as made and as minimised, and each on which TLC
differs from manyan-sem only as -strict does.
"""
import argparse
import collections
import concurrent.futures
import random
import re
import shutil
import sys
import tempfile
import zipfile
from pathlib import Path

import fuzz
import spec_runner
import tmpdirs  # noqa: E402,F401  (#1744)

# Templates by type: {i} int, {b} Boolean, {s} set, {q} sequence, {f} function,
# {r} record, {T} the type asked for, {v} a fresh bound name; {i:v} may use it.
# A set is a subset of {1, 2}, a sequence of at most two of them, a function of
# {1, 2} to 0..1, a record [a : 0..1, b : BOOLEAN]: every value stays finite.
ANY = [
    "(IF {b} THEN {T} ELSE {T})",
    "(CASE {b} -> {T} [] OTHER -> {T})",
    "(LET {v} == {T} IN {v})",
    "(LET {v}(w{v}) == w{v} IN {v}({T}))",
    "(LET RECURSIVE {v}(_) {v}(w{v}) == IF w{v} = 0 THEN {T} ELSE {v}(w{v} - 1) IN {v}(1))",
    "(LET {v}[w{v} \\in 0..1] == IF w{v} = 0 THEN {T} ELSE {v}[w{v} - 1] IN {v}[1])",
    "Id({T})",
    "Ap(LAMBDA z{v} : z{v}, {T})",
    "Fst({T}, {i})",
    "I!Id({T})",
    "[k{v} \\in {{1}} |-> {T}][1]",
    "[a |-> {T}].a",
    "<<{T}, {i}>>[1]",
    "[[a |-> {T}] EXCEPT !.a = @].a",
    "(CHOOSE {v} \\in {{{T}}} : TRUE)",
    "(LET {v} == {{[w{v} \\in {{1}} |-> {T}]}} IN IF {v} = {v} THEN {T} ELSE {T})",
    "(LET {v} == <<[w{v} \\in {{1}} |-> {T}], 1>> IN IF {v} = {v} THEN {T} ELSE {T})",
    "(LET {v}[w{v} \\in {{1}}] == {T} IN {v}[1])",
]
TEMPLATES = {
    "i": [
        "(({i} + {i}) % 3)", "(({i} - {i}) % 3)", "(({i} * {i}) % 3)", "(({i} ^ 2) % 3)", "(({i} \\div 2) % 3)", "((-{i}) % 3)",
        "Cardinality({s})", "Len({q})", "{f}[1]", "{r}.a", "Head(Append({q}, 1))", "(Sum({s}) % 3)", "(Twice(LAMBDA z{v} : (z{v} + {i}) % 3, {i}))",
        "(CHOOSE {v} \\in 0..2 : {v} = {i})", "FoldSet(LAMBDA a{v}, b{v} : (a{v} + b{v}) % 3, {i}, {s})",
        "(FoldFunction(LAMBDA a{v}, b{v} : (a{v} + b{v}) % 3, 0, {f}))", "FoldLeft(LAMBDA a{v}, b{v} : (a{v} + b{v}) % 3, {i}, {q})",
        "(SumSet({s}) % 3)", "I!Add({i})", "(({i} !! {i}) % 3)", "Cardinality(DOMAIN {f})", "BagCardinality(SetToBag({s}))",
        "(Cardinality({s} \\X {s}) % 3)", "(Cardinality(SUBSET {s}) % 3)", "Rec({i})", "(Len(SetToSeq({s})) % 3)",
        "(TLCEval({i}))", "Cardinality({{{v} \\in {s} : {b:v}}})",
        "(CopiesIn(1, SetToBag({s}) (+) SetToBag({s})) % 3)", "(CopiesIn(2, SetToBag({s}) (-) EmptyBag) % 3)",
        "(Cardinality(BagToSet(BagUnion({{SetToBag({s}), SetToBag({s})}}))) % 3)", "(BagCardinality(BagOfAll(LAMBDA z{v} : (z{v} % 2) + 1, SetToBag({s}))) % 3)",
    ],
    "b": [
        "TRUE", "FALSE", "({i} < {i})", "({i} <= {i})", "({i} = {i})", "({i} # {i})", "({i} >= {i})", "(~{b})",
        "({b} /\\ {b})", "({b} \\/ {b})", "({b} => {b})", "({b} <=> {b})", "({b} \\equiv {b})",
        "(\\E {v} \\in {s} : {b:v})", "(\\A {v} \\in {s} : {b:v})", "(\\E {v} \\in 0..2 : {b:v})",
        "(\\E <<a{v}, {v}>> \\in {s} \\X {s} : {b:v})", "(\\A {v}, w{v} \\in {s} : {b:v})",
        "({i} \\in {s})", "({i} \\notin {s})", "({s} \\subseteq {s})", "({s} = {s})", "({q} = {q})", "({f} = {f})", "({r} = {r})",
        "({q} \\in Seq({s}))", "({r} \\in [a : 0..1, b : BOOLEAN])", "({f} \\in [{{1, 2}} -> 0..1])",
        "({s} \\in SUBSET {s})", "({i} \\in UNION {{{s}, {s}}})", "({f} = {q})", "([a |-> {i}] = {r})",
        "(\"a\" = \"b\")", "({s} \\in {{{v} \\in SUBSET {{1, 2}} : {b}}})", "({i} \\in {{{v} + 1 : {v} \\in {s}}})",
        "IsFiniteSet(Seq({s}))", "IsABag(SetToBag({s}))", "BagIn({i}, SetToBag({s}))", "(SetToBag({s}) \\sqsubseteq SetToBag({s}))",
        "(Cardinality(SubBag(SetToBag({s}))) > {i})", "({i} \\in Int)", "({i} \\in Any)", "(ToString({i}) = ToString({i}))", "TLCSet(1, {i})", "({i} \\in Nat)", "({q} \\in STRING)", "({b} \\in BOOLEAN)",
    ],
    "s": [
        "{{}}", "{{1}}", "{{1, 2}}", "({s} \\cup {s})", "({s} \\cap {s})", "({s} \\ {s})", "{{{v} \\in {s} : {b:v}}}",
        "{{(({v} % 2) + 1) : {v} \\in {s}}}", "(UNION {{{s}, {s}}})", "(DOMAIN {f})", "(DOMAIN {q})",
        "({{(({i} % 2) + 1)}})", "(CHOOSE {v} \\in SUBSET {{1, 2}} : {v} = {s})", "(Range({q}))", "(1..Len({q}))",
    ],
    "q": [
        "<<>>", "<<1>>", "<<2, 1>>", "(IF Len({q}) < 2 THEN Append({q}, 1) ELSE Tail({q}))", "SubSeq({q} \\o {q}, 1, 1)",
        "(IF Len({q}) = 0 THEN <<2>> ELSE Tail({q}))", "SelectSeq({q}, LAMBDA z{v} : z{v} > ({i} % 2))",
        "SortSeq({q}, <)", "SubSeq([k{v} \\in 1..2 |-> ({i} % 2) + 1], 1, {i} % 3)", "Reverse({q})", "SetToSeq({s})",
        "[n{v} \\in 1..Len({q}) |-> (({q}[1] % 2) + 1)]",
    ],
    "f": [
        "[k{v} \\in {{1, 2}} |-> ({i} % 2)]", "[{f} EXCEPT ![1] = ({i} % 2)]", "[{f} EXCEPT ![2] = (@ + 1) % 2]",
        "(1 :> ({i} % 2) @@ 2 :> ({i} % 2))", "[{f} EXCEPT ![1] = 0, ![2] = 1]",
        "(CHOOSE {v} \\in [{{1, 2}} -> 0..1] : {v}[1] = 0 /\\ {v}[2] = 1)",
    ],
    "r": [
        "[a |-> ({i} % 2), b |-> {b}]", "[{r} EXCEPT !.a = ({i} % 2)]", "[{r} EXCEPT !.b = ~@]",
        "(CHOOSE {v} \\in [a : 0..1, b : BOOLEAN] : {v}.a = 0 /\\ {v}.b)",
    ],
}
ATOMS = {
    "i": ["0", "1", "2", "Lim"], "b": ["TRUE", "FALSE"], "s": ["{}", "{1}", "{1, 2}", "{2}"], "q": ["<<>>", "<<1>>", "<<1, 2>>"],
    "f": ["[k \\in {1, 2} |-> 0]"], "r": ["[a |-> 0, b |-> TRUE]"],
}
# What fails to evaluate, of any type: {T} of the type asked for.
ERRORS = [
    "Head(<<>>)", "<<{T}>>[2]", "[k{v} \\in {{1}} |-> {T}][0]", "(CASE FALSE -> {T})", "(CHOOSE {v} \\in {{}} : TRUE)",
    "[a |-> {T}].zz", "(IF Assert(FALSE, \"boom\") THEN {T} ELSE {T})", "(IF 1 + TRUE = 2 THEN {T} ELSE {T})",
    "(IF 1 \\div 0 = 0 THEN {T} ELSE {T})", "(IF 1 = \"a\" THEN {T} ELSE {T})", "[k{v} \\in {{1}} |-> {T}][Head(<<>>)]",
    "(IF Cardinality(Nat) = 0 THEN {T} ELSE {T})", "Tail(<<>>)", "(IF {{1}} \\subseteq 1 THEN {T} ELSE {T})",
    "(IF \\E {v} \\in Nat : FALSE THEN {T} ELSE {T})", "(CHOOSE {v} \\in Nat : FALSE)",
]
# What prints: in one model of ten, as the printed lines differ wherever the
# order or the number of evaluations does, which would hide every other difference.
PRINTS = ["(IF PrintT({i}) THEN {T} ELSE {T})", "Print({i}, {T})"]
# Where an error stands: {e} the error, {T} a sound expression.
AROUND = ["{e}", "{e}", "(IF {b} THEN {e} ELSE {T})", "(IF {b} THEN {T} ELSE {e})", "(LET u{v} == {e} IN {T})",
          "Fst({T}, {e})", "(CASE {b} -> {T} [] OTHER -> {e})", "Ap(LAMBDA z{v} : {T}, {e})"]

SUPPORT = """Id(a) == a
Fst(a, b) == a
Ap(F(_), a) == F(a)
Twice(F(_), a) == F(F(a))
RECURSIVE Sum(_)
Sum(S) == IF S = {} THEN 0 ELSE LET e == CHOOSE e \\in S : \\A f \\in S : e <= f IN e + Sum(S \\ {e})
RECURSIVE Rec(_)
Rec(n) == IF n <= 0 THEN 0 ELSE Rec(n - 1)
a !! b == a + 2 * b
Never == 1 < 0
Always == 0 < 1
"""
EXTENDED = """---- MODULE B ----
EXTENDS Integers
Old == 1
Reads == Old
====
"""
INSTANCED = """---- MODULE N ----
EXTENDS Integers
CONSTANT K
VARIABLE v
Id(a) == a
Add(a) == (a + K) % 3
D == K
E == 2
Uses == D
Act == v' = Add(v)
Inv == v # D
Live == <>(v = D)
====
"""
# The community modules a template's operator is of.
COMMUNITY = {"FiniteSetsExt": ["FoldSet", "SumSet"], "Functions": ["FoldFunction", "Range"],
             "SequencesExt": ["FoldLeft", "Reverse", "SetToSeq"]}
VARIABLES = {"i": "0..2", "s": "SUBSET {1, 2}", "q": "{<<>>, <<1>>, <<2>>, <<1, 1>>, <<1, 2>>, <<2, 1>>, <<2, 2>>}",
             "f": "[{1, 2} -> 0..1]", "r": "[a : 0..1, b : BOOLEAN]"}
# The slots an error may stand in.
SLOTS = ["init", "guard", "assign", "enabled", "inv", "constraint", "action_constraint", "view", "alias", "post",
         "assume", "property", "fairness", "subscript", "substitution", "replaced", "operator_argument"]


class Model:
    """A random model that has the slots it draws, one of them failing."""

    def __init__(self, rng):
        self.rng = rng
        self.names = 0
        self.bound = []        # int names in scope
        self.vars = {}         # name -> type, [] where a constant is made
        self.primed = []       # names that may be read primed
        self.pending = False   # the slot being made is still to fail
        self.features = set()
        self.prints = False

    def fresh(self):
        self.names += 1
        return f"j{self.names}"

    def leaf(self, t):
        state = [v for v, u in self.vars.items() if u == t]
        state += [f"{v}'" for v in self.primed if self.vars[v] == t]
        state += self.bound if t == "i" else []
        return self.rng.choice(state if state and self.rng.random() < 0.7 else ATOMS[t])

    def gen(self, t, d=0):
        r = self.rng
        if self.pending and (d >= 3 or r.random() < 0.3):
            self.pending = False
            return self.fill(r.choice(AROUND), t, d, error=r.choice(ERRORS))
        # A pending error keeps the expression growing until it lands.
        if d >= 3 or (not self.pending and r.random() < 0.2 + 0.15 * d):
            return self.leaf(t)
        anything = ANY + PRINTS if self.prints else ANY
        return self.fill(r.choice(anything) if r.random() < 0.3 else r.choice(TEMPLATES[t]), t, d)

    def fill(self, template, t, d, error=None):
        name = self.fresh()

        def hole(m):
            if m.group(1) == "v":
                return name
            if m.group(1) == "e":
                return self.fill(error, t, d + 1)
            kind = t if m.group(1) == "T" else m.group(1)
            if m.group(2):
                self.bound.append(name)
            try:
                return self.gen(kind, d + 1)
            finally:
                if m.group(2):
                    self.bound.pop()

        # Doubled braces are TLA+'s.
        parts = re.split(r"(\{\{|\}\}|\{[ibsqfrTve](?::v)?\})", template)
        return "".join("{" if p == "{{" else "}" if p == "}}" else
                       re.sub(r"\{([ibsqfrTve])(:v)?\}", hole, p) for p in parts)

    def slot(self, slot, t="b", constant=False):
        """An expression for slot, failing if it is the one drawn to."""
        saved = self.vars
        if constant:
            self.vars = {}
        self.pending = slot == self.failing
        e = self.gen(t, 0)
        if self.pending:
            self.pending = False
            e = self.fill(self.rng.choice(AROUND), t, 2, error=self.rng.choice(ERRORS))
        self.vars = saved
        return e

    def stateful(self, e, other):
        """e, mostly read with the state: TLC refuses a constant FALSE before it checks."""
        return f"({e} \\/ {other})" if self.rng.random() < 0.8 else e

    def chance(self, p, feature):
        """Whether the model has feature; it has the one that fails."""
        if self.rng.random() < p or feature == self.failing:
            self.features.add(feature)
            return True
        return False

    def assign(self, v):
        r, t = self.rng, self.vars[v]
        new = lambda: self.bounded(self.slot("assign", t), t)
        return r.choice([
            lambda: f"{v}' = {new()}",
            lambda: f"{v}' = {new()}",
            lambda: f"{v}' \\in {{{new()}, {new()}}}",
            lambda: f"{v}' \\in {VARIABLES[t]}",
            lambda: f"UNCHANGED {v}",
            lambda: f"(\\E q{v} \\in {{{new()}}} : {v}' = q{v})",
            lambda: f"(IF {self.slot('guard')} THEN {v}' = {new()} ELSE {v}' = {v})",
            lambda: f"(CASE {self.slot('guard')} -> {v}' = {new()} [] OTHER -> UNCHANGED {v})",
            lambda: f"(LET n{v} == {new()} IN {v}' = n{v})",
            lambda: f"({v}' = {new()} \\/ ({self.slot('guard')} /\\ UNCHANGED {v}))",
            lambda: f"Keep({v})" if t != "i" else f"I!Act" if v == "x" else f"Keep({v})",
        ])()

    def bounded(self, e, t):
        """e, kept in its type's finite set."""
        return f"(({e}) % 3)" if t == "i" else e

    def subscript(self):
        r = self.rng
        e = r.choice(["vars", "vars", "x", "<<x>>", "<<vars>>"])
        if self.failing == "subscript":
            return f"(<<vars, {r.choice(ERRORS[:6]).format(T='0', v=self.fresh())}>>)"
        return e

    def temporal(self, d=0):
        r = self.rng
        p = lambda: self.slot("property") if d == 0 or self.failing != "property" else self.gen("b", 1)
        action = lambda: r.choice(self.actions + ["Next", f"(x' # x /\\ {self.slot('property')})", "(x' = x)"])
        forms = [
            lambda: f"[]{p()}", lambda: f"<>{p()}", lambda: f"[]<>{p()}", lambda: f"<>[]{p()}", lambda: f"({p()} ~> {p()})",
            lambda: f"[][{action()}]_{self.subscript()}", lambda: f"[]<><<{action()}>>_{self.subscript()}",
            lambda: f"<>[][{action()}]_{self.subscript()}",
            lambda: f"{r.choice('WS')}F_{self.subscript()}({action()})",
            lambda: f"(\\A k{d} \\in {{0, 1}} : <>(x # k{d}))", lambda: f"(\\E k{d} \\in {{0, 1}} : []<>(x = k{d}))",
            lambda: "I!Live", lambda: "[](ENABLED " + action() + ")",
            lambda: p(),
        ]
        if d < 2:
            f = lambda: self.temporal(d + 1)
            forms += 2 * [
                lambda: f"({f()} /\\ {f()})", lambda: f"({f()} \\/ {f()})", lambda: f"({f()} => {f()})", lambda: f"(~{f()})",
                lambda: f"(FALSE /\\ {f()})", lambda: f"(TRUE => {f()})",
                lambda: f"({r.choice(['Never', 'Always', 'Lim = 1', 'Lim = 0', 'I!D = 1'])} /\\ {f()})", lambda: f"(LET P{d} == {f()} IN P{d})",
                lambda: f"Id({f()})", lambda: f"(IF Lim = 0 THEN {f()} ELSE {f()})",
                lambda: f"({p()} /\\ {f()})", lambda: f"({f()} <=> {f()})",
            ]
        return r.choice(forms)()

    def make(self):
        """The module, the configuration, N.tla where it is instantiated, and the options."""
        r = self.rng
        self.failing = r.choice(SLOTS) if r.random() < 0.6 else None
        self.prints = r.random() < 0.1
        others = r.sample(["i", "s", "q", "f", "r"], r.choice([0, 1, 1, 2]))
        self.vars = {"x": "i", **{f"y{i}": t for i, t in enumerate(others)}}
        variables = dict(self.vars)
        names = ", ".join(variables)
        cfg, defs, constants = [], [], ["Lim"]
        lim = str(r.randint(0, 1))
        replaced = self.chance(0.2, "replaced")
        if replaced:
            form = r.choice(["definition", "operator", "constant", "instance", "bracket", "scoped", "extended"])
            self.features.add(f"replacement {form}")
        symmetry = self.chance(0.12, "symmetry")
        if symmetry:
            constants.append("Procs")
            variables["p"] = self.vars["p"] = "proc"
            names = ", ".join(variables)

        # The instance: its substitutions, and what the configuration replaces in it.
        k = self.slot("substitution", "i", constant=True) if self.chance(0.3, "substitution") else "1"
        instance = f"I == INSTANCE N WITH K <- {k}, v <- x\n"

        rep = ""
        if replaced:
            body = self.slot("replaced", "i", constant=True)
            if r.random() < 0.5:
                body = f"(({body} + I!{r.choice(['D', 'Uses'])}) % 3)"
            if form == "definition":
                rep, line = f"Old == 0\nNew == {body}\nUse == Old\n", "CONSTANT Old <- New"
            elif form == "operator":
                constants.append("Op(_)")
                rep, line = f"New(a) == Fst(a, {body})\nUse == Op(1)\n", "CONSTANT Op <- New"
            elif form == "constant":
                constants.append("Cn")
                rep, line = f"New == {body}\nUse == Cn\n", "CONSTANT Cn <- New"
            elif form == "instance":
                rep, line = f"D == 0\nNew == {body}\nUse == D + I!Uses\n", "CONSTANT D <- New"
            elif form == "bracket":
                rep, line = f"E == {body}\nUse == I!Uses\n", "CONSTANT D <- [N] E"
            elif form == "extended":
                # The replaced definition is one the module extends and instantiates too.
                rep, line = f"J == INSTANCE B\nNew == (({body}) + J!Old) % 3\nUse == Old + J!Reads\n", "CONSTANT Old <- New"
            else:
                rep, line = f"New == {body}\nUse == I!D + I!Uses\n", "CONSTANT D <- [N] New"
            cfg.append(line)

        self.actions = []
        actions = []
        for i in range(r.randint(1, 3)):
            conj = [self.slot("guard")] if r.random() < 0.6 else []
            vs = [v for v in variables if v != "p"]
            conj += [self.assign(v) for v in vs]
            if symmetry:
                conj.append(r.choice(["UNCHANGED p", "p' \\in Procs", "p' \\in Procs \\ {p}"]))
            r.shuffle(conj)
            if r.random() < 0.25:
                self.primed = list(self.vars if "p" not in variables else [v for v in self.vars if v != "p"])
                conj.append(self.slot("guard"))
                self.primed = []
            actions.append(f"A{i} ==\n" + "\n".join(f"    /\\ {c}" for c in conj))
        self.actions = [f"A{i}" for i in range(len(actions))]

        def init(v, t):
            if t == "proc":
                return "p \\in Procs"
            e = lambda: self.bounded(self.slot("init", t, constant=True), t)
            return r.choice([lambda: f"{v} = {e()}", lambda: f"{v} \\in {VARIABLES[t]}",
                             lambda: f"{v} \\in {{{e()}, {e()}}}"])()

        initial = [init(v, t) for v, t in variables.items()]
        if replaced:
            initial.append(f"Use = Use" if r.random() < 0.5 else f"x \\in {{0, Use % 3}}")
        if self.vars.get("p"):
            del self.vars["p"]
        universe = ", ".join(f"{v} : {VARIABLES.get(t, 'Procs')}" for v, t in variables.items())
        typed = [f"{v} \\in {VARIABLES[t]}" if t != "q" else f"{v} \\in {VARIABLES['q']}"
                 for v, t in variables.items() if t != "proc"]
        defs.append("TypeOK ==\n" + "\n".join(f"    /\\ {c}" for c in typed))
        cfg.append("INVARIANT TypeOK")
        step = "[" + "Next]_vars"
        if self.chance(0.6, "property") or self.failing in ("fairness", "subscript", "enabled"):
            fair = []
            for _ in range(r.randint(0, 2)):
                a = r.choice(self.actions + ["Next"])
                if self.failing == "fairness":
                    a = f"({a} /\\ {self.slot('fairness')})"
                fair.append(f"{r.choice('WS')}F_{self.subscript()}({a})")
            if r.random() < 0.2:
                fair.append(f"(\\A k \\in {{0, 1}} : {r.choice('WS')}F_vars(Step(k)))")
            if self.failing == "fairness" and not fair:
                fair = [f"WF_vars(Next /\\ {self.slot('fairness')})"]
            box = "[][Next]_vars"
            defs.append("Spec == " + " /\\ ".join(["Init", box] + fair))
            cfg.append("SPECIFICATION Spec")
            for i in range(r.choice([1, 1, 2])):
                defs.append(f"Prop{i} == {self.temporal()}")
                cfg.append(f"PROPERTY Prop{i}")
        else:
            cfg += ["INIT Init", "NEXT Next"]
        if self.chance(0.6, "inv"):
            defs.append(f"Inv == {self.stateful(self.slot('inv'), 'x > 0')}")
            cfg.append("INVARIANT Inv")
        if self.chance(0.12, "enabled"):
            e = self.slot("enabled") if self.failing == "enabled" else "TRUE"
            defs.append(f"CanStep == ENABLED ({r.choice(self.actions)} /\\ {e}) \\/ {self.slot('inv') if r.random() < 0.3 else 'TRUE'}")
            cfg.append("INVARIANT CanStep")
        if self.chance(0.1, "instance invariant"):
            cfg.append("INVARIANT InstInv")
            defs.append("InstInv == I!Inv")
        if self.chance(0.15, "constraint"):
            defs.append(f"Constr == {self.stateful(self.slot('constraint'), 'x < 2')}")
            cfg.append("CONSTRAINT Constr")
        if self.chance(0.12, "action_constraint"):
            self.primed = list(self.vars)
            defs.append(f"AConstr == {self.stateful(self.slot('action_constraint'), 'x\' >= x')}")
            self.primed = []
            cfg.append("ACTION_CONSTRAINT AConstr")
        if self.chance(0.12, "view"):
            defs.append(f"View == <<{names}, {self.slot('view', r.choice('ib'))}>>" if r.random() < 0.5
                        else f"View == {self.slot('view', r.choice('isb'))}")
            cfg.append("VIEW View")
        if self.chance(0.1, "alias"):
            self.primed = list(self.vars) if r.random() < 0.3 else []
            defs.append(f"Alias == [{', '.join(f'{v} |-> {v}' for v in variables)}, z |-> {self.slot('alias', r.choice('ibsqr'))}]")
            self.primed = []
            cfg.append("ALIAS Alias")
        if self.chance(0.1, "post"):
            defs.append(f"Post == {self.slot('post', constant=True)}" if r.random() < 0.7 else "Post == TLCGet(\"distinct\") > 1")
            cfg.append("POSTCONDITION Post")
        assume = f"ASSUME {self.slot('assume', constant=True)}\n" if self.chance(0.1, "assume") else ""
        if symmetry:
            defs.append("Sym == Permutations(Procs)")
            cfg.append("SYMMETRY Sym")
            cfg.append("CONSTANT Procs = {p1, p2}")
        if self.chance(0.1, "operator_argument"):
            defs.append(f"HoInv == Twice(LAMBDA h : h /\\ {self.slot('operator_argument')}, TRUE) \\/ TRUE")
            cfg.append("INVARIANT HoInv")
        cfg.append(f"CHECK_DEADLOCK {r.choice(['TRUE', 'FALSE'])}")
        cfg.append(f"CONSTANT Lim = {lim}")

        body = (f"{SUPPORT}{instance}{rep}vars == <<{names}>>\nKeep(a) == a' = a\n"
                f"Init ==\n" + "\n".join(f"    /\\ {c}" for c in initial) + "\n" + "\n".join(actions) +
                "\nNext ==\n" + "\n".join(f"    \\/ A{i}" for i in range(len(actions))) +
                f"\nStep(k) == IF k = 0 THEN A0 ELSE A{len(actions) - 1}\nU == [{universe}]\n" + "\n".join(defs) + "\n")
        extends = ["Integers", "Sequences", "FiniteSets", "TLC", "Bags"]
        extends += [m for m, ops in COMMUNITY.items() if re.search(rf"\b({'|'.join(ops)})\(", body)]
        extends += ["B"] if "INSTANCE B" in body else []
        module = (f"---- MODULE M ----\nEXTENDS {', '.join(extends)}\nCONSTANTS {', '.join(constants)}\n"
                  f"VARIABLES {names}\n{body}{assume}====\n")
        options = [o for o in ["-continue", "-deadlock", "-difftrace", "-nowarning", "-view"] if r.random() < 0.06]
        return {"M.tla": module, "N.tla": INSTANCED, "B.tla": EXTENDED, "M.cfg": "\n".join(cfg) + "\n"}, options


def model(seed, i):
    return Model(random.Random(f"{seed}-{i}")).make()


STRICT = "tlc/sem: -strict's difference"


class Referees:
    def __init__(self, engine, sem, tlc, library):
        self.sem, self.tlc = sem, tlc
        # The engine and manyan-sem read CommunityModules from library, TLC from its class path.
        self.library = [f"-DTLA-Library={library}"] if library else []
        self.engine = engine + self.library

    def check(self, command, directory, options):
        """What command prints of the model in directory, as it is and as compared."""
        _, raw, code, killed = spec_runner.guarded(command + options + ["-fp", "1", "-config", "M.cfg", "M"],
                                                   directory, 120, fuzz.MEMORY)
        if killed:
            return None
        normal = spec_runner.normalize(raw, directory, nested=False) + f"exit {code}\n"
        return raw, code, normal

    def compare(self, files, options, pairs=("engine/tlc", "engine/sem", "tlc/sem"), want=None):
        """The disagreements among the pairs, as (pair, signature, why), and what was left out. want: a
        signature sought, so that TLC is not run where the engine already prints another."""
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp).resolve()
            found, left = [], []
            runs = {}

            def run(name, command, cfg=None):
                if name not in runs:
                    d = directory / name
                    d.mkdir()
                    for f, text in (files if cfg is None else {**files, "M.cfg": cfg}).items():
                        (d / f).write_text(text)
                    runs[name] = d, self.check(command, d, options)
                return runs[name]

            engine = lambda: run("engine", self.engine)[1]
            tlc = lambda: run("tlc", spec_runner.oracle_command(self.tlc))[1]
            if "engine/tlc" in pairs:
                ours = engine()
                if want and ours and " exit " in want and side(ours[2]) != want.split(" | ")[0]:
                    return found, left
                theirs = tlc()
                if ours is None or theirs is None:
                    left.append("engine/tlc: a run killed")
                elif '"tlc2.TLCGlobals.simulator" is null' in theirs[2]:   # docs/manual.md, "TLA⁺ or TLC"
                    left.append("engine/tlc: TLC crashes on TLCSet in a property")
                elif other_counterexample(files["M.cfg"], ours[2], theirs[2]):
                    left.append("engine/tlc: another counterexample under SYMMETRY")
                elif tlceval_crash(ours[0], theirs[0]):   # docs/manual.md, "TLA⁺ or TLC"
                    left.append("engine/tlc: TLC cannot read a variable inside TLCEval")
                elif missed(files["M.cfg"], ours[1], theirs[1]) and \
                        (run("whole", self.engine, unreduced(files["M.cfg"]))[1] or (None, None))[1] == 13:
                    left.append("engine/tlc: TLC misses a violation under VIEW or SYMMETRY")
                elif fuzz.differs(ours[2], theirs[2]):
                    found.append(("engine/tlc", signature(ours[2], theirs[2]), first_difference(ours[2], theirs[2])))
            if not {"engine/sem", "tlc/sem"} & set(pairs):
                return found, left
            cfg = files["M.cfg"]
            unread = re.search(r"^(VIEW|SYMMETRY|ALIAS)\b", cfg, re.M) or {"-view", "-continue", "-deadlock", "-difftrace"} & set(options)
            if unread:
                return found, left + ["sem: not comparable"]
            d = directory / "sem"
            d.mkdir()
            for f, text in files.items():
                (d / f).write_text(text)
            verdict = fuzz.model_verdict(self.sem, d, "M", options=self.library, universe="-")
            if "skip" in verdict:
                return found, left + [f"sem: {verdict['skip'].split(':')[0]}"]
            strict_d, strict = run("strict", self.engine + ["-strict"])

            def judged(result, d):
                # A module or configuration refused (150, 151, or a temporal formula TLC cannot
                # handle), as a constant FALSE constraint, comes before the assumptions: no
                # verdict of the model.
                if result is None or result[1] == 255 and not fuzz.VERDICT.search(result[0]) or result[1] in (150, 151) or "cannot handle the temporal formula" in result[0] \
                        or "Temporal formula is a tautology" in result[0]:
                    return None
                raw = fuzz.back_into(result[0])
                if "Deadlock reached" in raw and re.search(r"Temporal propert.*violated", raw):
                    return None
                return fuzz.judge(raw, result[1], verdict, self.sem, d, "M", cfg,
                                  options=self.library, universe="-")

            if strict is None:
                left.append("engine/sem: a run killed")
            why_strict = judged(strict, strict_d)
            if why_strict and "engine/sem" in pairs:
                found.append(("engine/sem", shape(why_strict), why_strict))
            elif strict and strict[1] not in (0, 10, 11, 12, 13) and not fuzz.VERDICT.search(strict[0]):
                left.append("sem: a verdict where the engine stops at an error")
            if "tlc/sem" in pairs:
                tlc()
                tlc_d, theirs = runs["tlc"]
                why = judged(theirs, tlc_d)
                if why and not why_strict and engine() and theirs and not fuzz.differs(engine()[2], theirs[2]):
                    left.append(STRICT)
                elif why:
                    found.append(("tlc/sem", shape(why), why))
            return found, left


def shape(text):
    """text's first line without its names and numbers, to tell one disagreement from another."""
    line = text.strip().split("\n")[0] if text.strip() else ""
    line = re.sub(r"\"[^\"]*\"|\{.*\}|<<.*>>|\bj\d+\b", "_", line)
    return re.sub(r"\d+", "N", line)[:160]


def first_difference(ours, theirs):
    a, b = ours.splitlines(), fuzz.back_into(theirs).splitlines()
    i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
    at = lambda lines: "\n".join(lines[i:i + 4])
    return f"line {i + 1}\n  engine: {at(a)}\n  TLC:    {at(b)}"


def unprinted(out):
    """out without the lines PrintT and Print write, each a value of its own."""
    return [l for l in out.splitlines() if l and not re.match(r'-?\d+(  |$)|<<|\{|\[|TRUE$|FALSE$|"', l)]


def other_counterexample(cfg, ours, theirs):
    """Under SYMMETRY, two behaviors that violate a temporal property, alike in all but the
    values of their states and the actions between them: each is a counterexample."""
    states = lambda out: [re.sub(r"^((?:State|Back to state) \d+:) <.*>$", r"\1", l) for l in out.splitlines() if not l.startswith("/\\ ")]
    theirs = fuzz.back_into(theirs)
    return (bool(re.search(r"^SYMMETRY\b", cfg, re.M)) and "Temporal propert" in ours and ours != theirs
            and states(ours) == states(theirs))


def tlceval_crash(ours, theirs):
    """TLC stops inside TLCEval at a variable it should read, and Manyan does not."""
    crash = lambda out: "tlc2.module.TLCEval.tlcEval" in out and "is either undefined or not an operator" in out
    return crash(theirs) and not crash(ours)


def missed(cfg, ours, theirs):
    """Under VIEW or SYMMETRY, a temporal violation (13) that only Manyan reports."""
    return bool(re.search(r"^(VIEW|SYMMETRY)\b", cfg, re.M)) and ours == 13 and theirs == 0


def unreduced(cfg):
    return re.sub(r"(?m)^(VIEW|SYMMETRY)\b.*\n", "", cfg)


def side(out):
    """One referee's part of a signature: its errors and exit status."""
    errors = re.findall(r"^Error: (?!The behavior|The following)(.*)$", out, re.M)
    errors += re.findall(r"^: (.*)$", out, re.M)   # a Java exception's message
    return "; ".join(map(shape, errors[:3])) + " exit " + out.rsplit("exit ", 1)[-1].strip()


def signature(ours, theirs):
    """What differs: each side's errors and exit status, else the first line that does."""
    if unprinted(ours) == unprinted(fuzz.back_into(theirs)):
        return "printed lines only | the rest is the same"
    a, b = side(ours), side(fuzz.back_into(theirs))
    if a == b:
        x, y = ([l for l in o.splitlines() if l] for o in (ours, fuzz.back_into(theirs)))
        a, b = next(((shape(p), shape(q)) for p, q in zip(x, y) if p != q), (a, b))
    return f"{a} | {b}"


OPEN, CLOSE = "([{", ")]}"
LITERALS = ["TRUE", "0", "{}", "<<>>"]


def groups(text):
    """(start, end, depth) of each bracketed group, << >> too."""
    stack, found = [], []
    for m in re.finditer(r"<<|>>|[()\[\]{}]|\"[^\"\n]*\"", text):
        token = m.group()
        if token[0] == '"':
            continue
        if token in OPEN or token == "<<":
            stack.append(m.start())
        elif stack:
            found.append((stack.pop(), m.end(), len(stack)))
    return sorted(found, key=lambda g: (g[2], g[0] - g[1]))   # outermost and largest first


def smaller(files, options):
    """Candidates smaller than (files, options), the biggest cuts first."""
    for o in options:
        yield files, [x for x in options if x != o]
    lines = files["M.cfg"].splitlines(True)
    for i in range(len(lines)):
        yield {**files, "M.cfg": "".join(lines[:i] + lines[i + 1:])}, options
    text = files["M.tla"]
    # A definition with the lines indented under it, then one conjunct or disjunct.
    for m in re.finditer(r"^(?!----|====|EXTENDS|CONSTANTS|VARIABLES|RECURSIVE)\S.*\n(?:[ \t].*\n)*", text, re.M):
        yield {**files, "M.tla": text[:m.start()] + text[m.end():]}, options
    for m in re.finditer(r"^[ \t]+(?:/\\|\\/) .*\n", text, re.M):
        yield {**files, "M.tla": text[:m.start()] + text[m.end():]}, options
    for m in re.finditer(r" (?:/\\|\\/) [WS]F_[\w<>]+\([^()\n]*\)", text):
        yield {**files, "M.tla": text[:m.start()] + text[m.end():]}, options
    for start, end, depth in groups(text):
        inner = [(a, b) for a, b, d in groups(text[start + 1:end - 1]) if d == 0]
        outer = start
        # The operator applied to the group goes with it.
        applied = re.search(r"[A-Za-z_][\w!]*$", text[:start])
        if applied and text[start] in "([":
            outer = applied.start()
        for a, b in inner:
            yield {**files, "M.tla": text[:outer] + text[start + 1 + a:start + 1 + b] + text[end:]}, options
        for literal in LITERALS:
            if len(literal) < end - outer:
                yield {**files, "M.tla": text[:outer] + literal + text[end:]}, options


def minimise(referees, files, options, pair, sig, budget=150):
    """The smallest model found, by cutting, that pair still disagrees on in the same way."""
    tried = 0
    progress = True
    while progress and tried < budget:
        progress = False
        for candidate, fewer in smaller(files, options):
            if tried >= budget:
                break
            tried += 1
            found, _ = referees.compare(candidate, fewer, (pair,), sig if pair == "engine/tlc" else None)
            if any(p == pair and s == sig for p, s, _ in found):
                files, options, progress = candidate, fewer, True
                break
    return files, options


def check_jar(tlc):
    """The TLC jar of the command is of the Makefile's TLA_REV (make assembles it from parts it pins by SHA-256)."""
    jar = next(p for a in tlc.split() for p in a.split(":") if p.endswith("tla2tools.jar"))
    pin = re.search(r"^TLA_REV = (\w+)", (fuzz.ROOT / "Makefile").read_text(), re.M).group(1)
    with zipfile.ZipFile(jar) as z:
        revision = re.search(r"X-Git-Revision: (\S+)", z.read("META-INF/MANIFEST.MF").decode())
    found = revision.group(1) if revision else "none"
    if found != pin:
        sys.exit(f"{jar} is not the pinned jar: TLC {found}, the Makefile's {pin}")
    print(f"TLC {found[:7]}", flush=True)


def read_known(path):
    """The known disagreements: (issue, pair, pattern) for each line `ISSUE PAIR PATTERN`."""
    lines = [l.split(None, 2) for l in path.read_text().splitlines() if l.strip() and not l.startswith("#")]
    return [(int(issue), pair, re.compile(pattern)) for issue, pair, pattern in lines]


def known_issue(known, closed, pair, options, sig, why, cfg):
    """The open issue that names this disagreement, or None where it is new: of no line of the
    file, or of one whose issue is closed, which is a regression."""
    text = "\n".join([" ".join(options), sig, why, cfg])
    return next((issue for issue, p, pattern in known if p == pair and issue not in closed and pattern.search(text)), None)


def write(directory, files, options):
    directory.mkdir(parents=True, exist_ok=True)
    for f, text in files.items():
        (directory / f).write_text(text)
    (directory / "options").write_text(" ".join(options) + "\n")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("engine")
    parser.add_argument("--sem")
    parser.add_argument("--tlc")
    parser.add_argument("--library", help="CommunityModules' modules, for manyan-sem")
    parser.add_argument("--runs", type=int, default=200)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--only", type=int)
    parser.add_argument("--memory", type=int, default=fuzz.MEMORY, help="MB for each run")
    parser.add_argument("--keep", type=Path)
    parser.add_argument("--known", type=Path, default=Path(__file__).with_name("joints_known.txt"))
    parser.add_argument("--closed", default="", help="numbers of closed issues: their entries no longer excuse")
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    indices = [args.only] if args.only is not None else range(args.runs)
    if args.write:
        for i in indices:
            write(args.write / f"{args.seed}-{i}", *model(args.seed, i))
        return 0
    if not (args.sem and args.tlc):
        parser.error("needs --sem and --tlc")
    fuzz.MEMORY = args.memory
    check_jar(args.tlc)
    referees = Referees([str(Path(args.engine).resolve())], str(Path(args.sem).resolve()), args.tlc,
                        args.library and str(Path(args.library).resolve()))

    def one(i):
        files, options = model(args.seed, i)
        return i, files, options, referees.compare(files, options)

    known = read_known(args.known)
    closed = {int(n) for n in re.findall(r"\d+", args.closed)}
    counts, skipped, first, failed = collections.Counter(), collections.Counter(), {}, 0
    seen, new = collections.Counter(), 0
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        # Every model first, each disagreement kept as it is found; then one of each kind is minimised.
        for i, files, options, (found, left) in pool.map(one, indices):
            skipped.update(left)
            failed += bool(found)
            issues = [known_issue(known, closed, pair, options, sig, why, files["M.cfg"])
                      for pair, sig, why in found]
            new += None in issues   # models with a disagreement that no open issue names
            seen.update(set(issues) - {None})
            if args.keep and STRICT in left:
                write(args.keep / f"{args.seed}-{i}-strict", files, options)   # for review, not a failure
            for (pair, sig, why), issue in zip(found, issues):
                counts[pair] += 1
                if issue or (pair, sig) in first:
                    continue
                kept = args.keep and args.keep / f"{args.seed}-{i}-{pair.replace('/', '-')}"
                first[pair, sig] = i, files, options, why, kept
                print(f"FAIL {args.seed}-{i} {pair} {' '.join(options)}\n{why}", flush=True)
                if kept:
                    write(kept / "original", files, options)
                    (kept / "signature").write_text(f"{pair}\t{sig}\n")
                    (kept / "why").write_text(why + "\n")

        def reduce(found):
            (pair, sig), (i, files, options, why, kept) = found
            small, fewer = minimise(referees, files, options, pair, sig)
            if kept:
                write(kept / "minimised", small, fewer)
            return f"--- {args.seed}-{i} {pair} minimised {' '.join(fewer)}\n{small['M.tla']}{small['M.cfg']}"

        for text in pool.map(reduce, first.items()):
            print(text, flush=True)
    total = len(indices)
    print(f"{total - failed}/{total} random models have one answer from every referee, {failed} another; "
          f"{len(first)} kinds of disagreement, {', '.join(f'{p} {counts[p]}' for p in ['engine/tlc', 'engine/sem', 'tlc/sem'])}; "
          f"left out {', '.join(f'{v} {k}' for k, v in sorted(skipped.items())) or 'none'}")
    print(f"known: {', '.join(f'#{n} {seen[n]}' for n in sorted(seen)) or 'none'}; {new} models new")
    return 1 if new else 0


if __name__ == "__main__":
    sys.exit(main())
