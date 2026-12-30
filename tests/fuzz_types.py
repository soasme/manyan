"""Fuzz -typecheck against Apalache on generated modules.

usage: fuzz_types.py MANYAN --oracle JAVA [--runs N] [--seed S] [--minutes M]

Makes modules of annotated and unannotated definitions, most of them well
typed, from the type annotation standard's table of operators
(types_standard.py): an expression of a type is a row whose result it is,
its operands made the same way. Here and there an operand has another
type than it should, or an annotation says other than the definition.
Manyan and Apalache must give one outcome (typecheck_runner.py, which has
JAVA too). Modules leave out what §14 of the standard lists as different.

A module that differs is shrunk, printed, and kept in .obj/types-S-I.tla.
"""
import argparse
import random
import re
import shlex
import sys
import tempfile
import time
from pathlib import Path

import types_standard
import typecheck_runner
import tmpdirs  # noqa: E402,F401  (#1744)

INT, BOOL, STR, SORT = ("Int",), ("Bool",), ("Str",), ("PROC",)
FIELDS, TAGS = ("f", "g", "h"), ("A", "B", "None", "Some")
NAMED = r"^(?:RECURSIVE |  )?([Dcv]\d+)"   # a line that defines or declares a name
# the rows of the table, those on integers alone of `Naturals`, `Integers`, `Reals`
ROWS = [(number, ["Integers"] if "Reals" in modules else modules, *row) for number, modules, *row in types_standard.rows()
        if number not in types_standard.APALACHE_FAILS and "Real" not in row[2]]
ACTIONS = {f"T{k}" for k in range(58, 70)}   # §6.4
STANDARD = ["Integers", "Sequences", "FiniteSets", "Bags", "TLC", "Apalache", "Variants", "Option"]


def parse(text):
    """A type of the standard's table: Int and the like ("Int",), Set(T) ("Set", T),
    T -> U ("->", T, U), <<T, U>> ("<<", T, U), (T, U) => V ("=>", T, U, V), a variable
    ("var", a), and a record or a variant ("{", ((f, T), ...), variable or None), or "|"."""
    tokens = re.findall(r"\w+|->|=>|<<|>>|\S", text)
    at = 0

    def take(token=None):
        nonlocal at
        if token and tokens[at] != token:
            return False
        at += 1
        return tokens[at - 1]

    def look(k=0):
        return tokens[at + k] if at + k < len(tokens) else ""

    def commas(close):
        items = []
        while not take(close):
            items.append(whole())
            if look() == ",":
                take()
        return items

    def whole():
        left = [simple()] if look() != "(" else (take(), commas(")"))[1]
        if look() == "=>":
            take()
            return ("=>", *left, whole())
        if look() == "->":
            take()
            return ("->", left[0], whole())
        return left[0]

    def simple():
        token = take()
        if token in ("Set", "Seq"):
            return (token, *(take(), commas(")"))[1])
        if token == "<<":
            return ("<<", *commas(">>"))
        if token == "{":
            fields, tail = [], None
            while not take("}"):
                if look(1) == ":":
                    name = take()
                    take()
                    fields.append((name, whole()))
                else:
                    tail = take()
                if look() == ",":
                    take()
            return ("{", tuple(fields), tail)
        if token == "Variant":
            take()
            tail = take()
            take()
            return ("|", (), tail)
        if look() == "(":
            options, tail = [(token, (take(), commas(")"))[1][0])], None
            while look() == "|":
                take()
                name = take()
                if look() == "(":
                    options.append((name, (take(), commas(")"))[1][0]))
                else:
                    tail = name
            return ("|", tuple(options), tail)
        return ("var", token) if re.fullmatch("[a-z]", token) else (token,)
    return whole()


def show(t):
    if t[0] == "var":
        return t[1]
    if t[0] == "=>":
        return f"({', '.join(map(show, t[1:-1]))}) => {show(t[-1])}"
    if t[0] == "->":
        return f"({show(t[1])}) -> {show(t[2])}"
    if t[0] == "<<":
        return f"<<{', '.join(map(show, t[1:]))}>>"
    if t[0] == "{":
        return "{ " + ", ".join([f"{f}: {show(u)}" for f, u in t[1]] + ([t[2]] if t[2] else [])) + " }"
    if t[0] == "|":
        options = [f"{f}({show(u)})" for f, u in t[1]] + ([t[2]] if t[2] else [])
        return "(" + " | ".join(options) + ")" if t[1] else f"Variant({t[2] or ''})"
    return f"{t[0]}({show(t[1])})" if t[1:] else t[0]


def fill(t, given):
    """t with the variables given has replaced; a row's by what it adds to the fields."""
    if t[0] == "var":
        return given.get(t[1], t)
    if t[0] in "{|":
        fields, tail = given.get(t[2], ((), t[2]))
        return (t[0], tuple(sorted((*((f, fill(u, given)) for f, u in t[1]), *fields))), tail)
    return (t[0], *(fill(u, given) for u in t[1:]))


def variables(t, rows=False):
    """The variables of t, or those that are its rows."""
    if t[0] == "var":
        return set() if rows else {t[1]}
    if t[0] in "{|":
        return set().union({t[2]} if rows and t[2] else (), *(variables(u, rows) for _, u in t[1]))
    return set().union(*(variables(u, rows) for u in t[1:]))


def match(pattern, t, given):
    """Whether pattern, its variables given, is t; given gains the others."""
    if pattern[0] == "var":
        return given.setdefault(pattern[1], t) == t
    if pattern[0] != t[0] or (pattern[0] not in "{|" and len(pattern) != len(t)):
        return False
    if pattern[0] in "{|":
        left = dict(t[1])
        if not all(f in left and match(u, left.pop(f), given) for f, u in pattern[1]):
            return False
        rest = (tuple(sorted(left.items())), t[2])
        return given.setdefault(pattern[2], rest) == rest if pattern[2] else rest == ((), None)
    return all(match(p, u, given) for p, u in zip(pattern[1:], t[1:]))


class Row:
    """An expression with holes, as the table has it. known is as a name's in Module.environment."""

    def __init__(self, parameters, expression, scheme, known=True):
        self.known, self.expression = known, expression
        parameters = re.findall(r"(\w+)(\(_[_, ]*\))?", parameters)
        self.names = [name for name, _ in parameters]
        applied = "".join(rf"{name}\(\w+(?:, \w+)*\)|" for name, operator in parameters if operator)
        self.tokens = re.findall(rf'{applied}"[^"]*"|[WS]F_|_|\\?\w+|\s+|.', expression)
        self.lambdas = any(name in self.tokens for name, operator in parameters if operator)
        self.type = scheme if scheme[0] == "=>" and self.names else ("=>", scheme)


class Node:
    """An expression: strings and the nodes in it. A node may become another in shrinking."""

    def __init__(self, *parts):
        self.parts = list(parts)

    def __str__(self):
        return "".join(map(str, self.parts))

    def inside(self):
        for part in self.parts:
            if isinstance(part, Node):
                yield part
                yield from part.inside()


class Module:
    """A module, and maybe another, inner, that it has an instance of."""

    def __init__(self, rng, name, outer=None):
        self.rng, self.name, self.outer = rng, name, outer
        self.inner = Module(rng, name + "Inner", self) if not outer and rng.random() < 0.15 else None
        self.community = not outer and rng.random() < 0.15
        modules = STANDARD + (sorted(types_standard.COMMUNITY - {"BagsExt", "Functions"}) if self.community else [])
        self.modules = modules
        # an assumption has no action; and one in a LAMBDA or a recursive operator is for SANY's levels to judge
        assumption, actions = rng.random() < 0.3, not (self.inner or outer) and rng.random() < 0.2
        self.rows = [Row(p, e, parse(s)) for number, needs, p, e, s in ROWS
                     if set(needs) <= set(modules) and (number not in ACTIONS or actions and not assumption)]
        self.wrong = rng.choice([0, 0, 0.01, 0.03])
        self.count = 100 if outer else 0
        self.exports = []
        self.recursion = not actions
        self.lambdas = not actions   # whether an operand may be a LAMBDA: not in another, nor in a recursive or LOCAL definition (§14)
        self.units = []   # nodes, each a definition, a declaration or an assumption
        self.environment = []   # (name, type, whether its type is known where it is used)
        self.aliases = {}
        for _ in range(rng.randint(0, 3)):
            self.declaration()
        if self.inner:
            self.instance()
        for _ in range(rng.randint(1, 6)):
            self.definition()
        if assumption:
            self.units.append(Node("ASSUME ", self.make(BOOL, 2, [v for v in self.environment if v[0][0] == "c"])))

    def fresh(self, prefix):
        self.count += 1
        return f"{prefix}{self.count}"

    def random_type(self, depth, names=()):
        rng = self.rng
        if names and rng.random() < 0.4:
            return ("var", rng.choice(names))
        kind = rng.choice(["Set", "Seq", "->", "<<", "{", "|"]) if depth and rng.random() < 0.6 else "leaf"
        inner = lambda: self.random_type(depth - 1, names)
        if kind == "leaf":
            return rng.choice([INT, INT, BOOL, STR, SORT])
        if kind in ("Set", "Seq"):
            return (kind, inner())
        if kind == "->":
            return (kind, inner(), inner())
        if kind == "<<":
            return (kind, *(inner() for _ in range(rng.randint(1, 3))))
        labels = rng.sample(FIELDS if kind == "{" else TAGS[:2], rng.randint(1, 2))
        return (kind, tuple(sorted((f, inner()) for f in labels)), None)

    def leaf(self, t):
        if t[0] == "var" or t[0] in "{|" and t[2]:
            return Node("(CHOOSE e \\in {} : TRUE)")
        if t[0] == "->":
            return Node("[", x := self.fresh("x"), " \\in {", self.leaf(t[1]), "} |-> ", self.leaf(t[2]), "]")
        if t[0] == "<<":
            return Node("<<", *self.commas(self.leaf(u) for u in t[1:]), ">>")
        if t[0] == "{":
            return Node("[", *self.commas(Node(f"{f} |-> ", self.leaf(u)) for f, u in t[1]), "]")
        if t == ("|", (), None):
            return self.leaf(("var", "a"))
        if t[0] == "|":
            tag, u = self.rng.choice(t[1])
            return Node(f'Variant("{tag}", ', self.leaf(u), ")")
        return Node({"Int": str(self.rng.randint(0, 3)), "Bool": "TRUE", "Str": '"s"', "PROC": '"p_OF_PROC"',
                     "UNIT": "UNIT", "Set": "{}", "Seq": "<<>>"}[t[0]])

    def commas(self, nodes):
        parts = []
        for node in nodes:
            parts += [", ", node] if parts else [node]
        return parts

    def make(self, t, depth, environment):
        """An expression of the type t, or now and then of another."""
        rng = self.rng
        if rng.random() < self.wrong:
            t = self.random_type(1)
        known = [name for name, u, _ in environment if u == t]
        if known and rng.random() < (0.5 if depth else 0.9):
            return Node(rng.choice(known))
        if depth <= 0:
            return self.leaf(t)
        if rng.random() < 0.08:
            return self.let(t, depth, environment)
        for row in rng.sample(self.rows, len(self.rows)):
            given = {}
            if row.lambdas and not self.lambdas:
                continue
            if row.type[-1][0] == "var" and rng.random() < 0.7 or not match(row.type[-1], t, given):
                continue
            for v in variables(row.type, rows=True) - set(given):
                given[v] = (), None
            for v in variables(row.type) - set(given):
                given[v] = self.random_type(1)
            return self.apply(row, given, depth - 1, environment)
        return self.leaf(t)

    def apply(self, row, given, depth, environment):
        operands = {p: fill(u, given) for p, u in zip(row.names, row.type[1:])}
        renamed, parts = {}, []
        for token in row.tokens:
            head, _, bound = token.partition("(")
            if bound:
                for x in bound[:-1].split(", "):
                    renamed.setdefault(x, self.fresh("x"))
        for token in row.tokens:
            head, _, bound = token.partition("(")
            if bound:
                u = operands[head]
                names = [renamed[x] for x in bound[:-1].split(", ")]
                parts.append(self.make(u[-1], depth, environment + [(x, v, False) for x, v in zip(names, u[1:])]))
            elif token in operands and not (parts and str(parts[-1])[-1:] in (".", "!")):
                u = operands[token]
                if u[0] == "=>":
                    names = [self.fresh("x") for _ in u[1:-1]]
                    rows, self.rows, self.lambdas = self.rows, [r for r in self.rows if r.known], False
                    parts.append(Node(f"LAMBDA {', '.join(names)} : ", self.make(
                        u[-1], depth, [v for v in environment if v[2]] + [(x, v, False) for x, v in zip(names, u[1:])])))
                    self.rows, self.lambdas = rows, True
                else:
                    operand = self.make(u, depth, environment)
                    parts.append(Node("(", operand, ")") if parts and str(parts[-1])[-1:] == "_" else operand)
            else:
                parts.append(renamed.get(token, token))
        return Node("(", *parts, ")")

    def let(self, t, depth, environment):
        """A LET, whose definition names around it only what has a known type without variables (§14), as has a LAMBDA."""
        rows = self.rows
        self.rows = [r for r in rows if r.known]
        around = [v for v in environment if v[2]]
        node, row = self.operator(self.fresh("L"), depth - 1, around, recursive=False)
        self.rows = rows + [row] * 20
        body = self.make(t, depth - 1, environment)
        self.rows = rows
        return Node("(LET ", node, " IN ", body, ")")

    def annotated(self, scheme):
        """A comment with the type scheme, or near it."""
        rng = self.rng
        if rng.random() < 0.1:
            swap = rng.choice(["Int", "Bool", "Str", "Set", "Seq"])
            text = re.sub(rf"\b{swap}\b", {"Set": "Seq", "Seq": "Set"}.get(swap, rng.choice(["a", "PROC", "Int"])), show(scheme), count=1)
        elif self.aliases and rng.random() < 0.5:
            text = show(scheme)
            for name, t in self.aliases.items():
                text = text.replace(show(t), f"${name}")
        else:
            text = show(scheme)
        if rng.random() < 0.1:
            return f'(* @type("{text}") *)\n'
        return f"\\* @type: {text};\n"

    def operator(self, name, depth, environment, recursive):
        """A definition of an operator, and the row its uses are."""
        rng = self.rng
        names = ["a", "b"][:rng.choice([0, 0, 1, 2])]
        annotate = recursive or rng.random() < 0.7
        types = [self.random_type(2, names) for _ in range(rng.randint(1 if recursive else 0, 3))]
        if types and rng.random() < 0.15:
            types[0] = ("=>", self.random_type(1, names), self.random_type(1, names))
        result = self.random_type(2, names)
        parameters = [self.fresh("p") for _ in types]
        scheme = ("=>", *types, result)
        inner = environment + [(p, t, annotate and not variables(t)) for p, t in zip(parameters, types) if t[0] != "=>"]
        rows = self.rows
        if types and types[0][0] == "=>":
            self.rows = rows + [Row("(x)", f"{parameters[0]}(x)", types[0], annotate and not variables(types[0]))] * 5
        written = ", ".join(p + "(_)" * (t[0] == "=>") for p, t in zip(parameters, types))
        row = Row(f"({written})", f"{name}({', '.join(parameters)})" if parameters else name, scheme)
        if recursive:
            self.rows = self.rows + [row] * 10
        outer, self.lambdas = self.lambdas, self.lambdas and not recursive
        body = self.make(result, depth, inner)
        self.rows, self.lambdas = rows, outer
        note = self.annotated(scheme) if annotate else ""
        node = Node(note, f"{name}({written})" if parameters else name, " == ", body)
        node.written = written
        return node, row

    def definition(self):
        rng = self.rng
        name = self.fresh("D")
        if rng.random() < 0.15:   # a function
            t = ("->", self.random_type(1), self.random_type(1))
            x = self.fresh("x")
            body = self.make(t[2], 2, self.environment + [(x, t[1], False)])
            note = self.annotated(t) if rng.random() < 0.7 else ""
            self.units.append(Node(note, f"{name}[{x} \\in ", self.make(("Set", t[1]), 1, self.environment), "] == ", body))
            self.environment = self.environment + [(name, t, bool(note))]
            return
        recursive = self.recursion and rng.random() < 0.1
        local, lambdas = bool(self.outer) and not recursive and rng.random() < 0.2, self.lambdas
        self.lambdas = lambdas and not local
        node, row = self.operator(name, 3, self.environment, recursive)
        self.lambdas = lambdas
        if recursive:
            written = node.written
            node = Node(f"RECURSIVE {name}({', '.join('_' for _ in row.type[1:-1])})\n", node)
            node.written = written
            if any(t[0] == "=>" for t in row.type[1:-1]):
                return   # RECURSIVE declares no operator that takes operators
        if local:
            node.parts.insert(1, "LOCAL ")
        else:
            self.exports.append((node.written, row))
        self.units.append(node)
        self.rows = self.rows + [row] * 8

    def instance(self):
        given = self.commas(Node(f"{name} <- ", self.make(fill(t, {"a": INT}), 1, self.environment))
                            for name, t, _ in self.inner.environment if name[0] in "cv")
        self.units.append(Node("I == INSTANCE ", self.inner.name, " WITH " if given else "", *given))
        self.rows = self.rows + [
            Row(f"({written})", "I!" + row.expression, row.type) for written, row in self.inner.exports] * 8

    def declaration(self):
        rng = self.rng
        if rng.random() < 0.3:
            name = rng.choice([a for a in ("one", "twoWords", "three3") if not (self.outer and a in self.aliases)])   # §14
            self.aliases[name] = self.random_type(1)
            self.units.append(Node(f"\\* @typeAlias: {name} = {show(self.aliases[name])};\n{self.fresh('D')} == TRUE"))
            return
        constant = rng.random() < 0.5
        name, t = self.fresh("c" if constant else "v"), self.random_type(2, ["a"] if rng.random() < 0.15 else ())
        note = self.annotated(t).replace("\n", "\n  ")
        self.units.append(Node(f"{'CONSTANT' if constant else 'VARIABLE'}\n  {note}{name}"))
        self.environment = self.environment + [(name, t, not variables(t))]

    def __str__(self):
        return (self.inner.text() if self.inner else "") + self.text()

    def text(self):
        return "\n".join([f"---- MODULE {self.name} ----", f"EXTENDS {', '.join(self.modules)}", *map(str, self.units), "====", ""])


class Differential:
    def __init__(self, engine, java, directory):
        self.engine, self.directory = engine, directory
        self.apalache = typecheck_runner.Apalache(java, directory)
        for module in types_standard.COMMUNITY:
            name, text = types_standard.stub(module)
            (directory / f"{name}.tla").write_text(text)

    def outcomes(self, module):
        path = self.directory / f"{module.name}.tla"
        path.write_text(module.text())
        if module.inner:
            (self.directory / f"{module.inner.name}.tla").write_text(module.inner.text())
        ours, printed = typecheck_runner.run(self.engine, path, self.directory, 500)
        theirs = self.apalache.outcome(path)
        if "Level error" in printed:   # SANY's too; Apalache's copies of the modules have other levels
            theirs = ours
        path.unlink()
        if "some declaration" in theirs:
            ours, theirs = typecheck_runner.unnamed(ours), typecheck_runner.unnamed(theirs)
        if module.inner:   # Apalache's names and places are an instance's (§14)
            ours, theirs = (re.sub(r"(?<=\[FAILED\]) .*|too general: .*\n", "", outcome) for outcome in (ours, theirs))
        return ours, theirs

    def differ(self, module):
        """The outcomes, and whether they differ. Which of several definitions
        with type errors is reported may (§14): then each alone, with what it
        uses, must have one outcome."""
        ours, theirs = self.outcomes(module)
        if ours == theirs or (ours.endswith("exit 150\n") and re.match(r"Type checker \[FAILED\] ?\nexit 255", theirs)):
            return ours, theirs, False
        if not (ours.endswith("exit 120\n") and theirs.endswith("exit 120\n")):
            return ours, theirs, True
        units, failed, differ = module.units, [], False
        for unit in units:
            module.units = needed(units, unit)
            if len(module.units) == len(units) or any(u in failed for u in module.units):
                continue
            alone = self.outcomes(module)
            differ |= alone[0] != alone[1]
            if alone[0].endswith("exit 120\n"):
                failed.append(unit)
        module.units = units
        return ours, theirs, differ or len(failed) < 2

    def kind(self, module):
        """What differs, without names and places, so that a smaller module that differs alike is the same finding."""
        ours, theirs, differ = self.differ(module)
        return (ours[:20], theirs[:20]) if differ else None


def needed(units, unit):
    """unit, the units that define what it uses, and the aliases."""
    wanted, before = [unit], None
    while wanted != before:
        before = wanted
        names = set(re.findall(r"\b[Dcv]\d+", "\n".join(map(str, wanted))))
        wanted = [u for u in units if u in before or "@typeAlias" in str(u) or "INSTANCE" in str(u) or names & set(re.findall(NAMED, str(u), flags=re.M))]
    return wanted


def shrink(module, kind, differs, limit=400):
    """module, made smaller while differs gives it the same kind."""
    def attempt():
        nonlocal limit
        limit -= 1
        return limit > 0 and differs(module) == kind
    changed = True
    while changed and limit > 0:
        changed = False
        for units in [module.units] + ([module.inner.units] if module.inner else []):
            for i in reversed(range(len(units))):
                unit = units.pop(i)
                if attempt():
                    changed = True
                else:
                    units.insert(i, unit)
        for unit in module.units + (module.inner.units if module.inner else []):
            for node in list(unit.inside()):
                kept = node.parts
                for smaller in [["1"], ["TRUE"], *([inner] for inner in node.inside())]:
                    if len(str(Node(*smaller))) >= len(str(Node(*kept))):
                        continue
                    node.parts = smaller
                    if attempt():
                        changed = True
                        break
                    node.parts = kept
    return module


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("engine")
    parser.add_argument("--oracle", required=True)
    parser.add_argument("--runs", type=int, default=200)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--minutes", type=float, default=60)
    args = parser.parse_args()
    end = time.time() + 60 * args.minutes
    counts, found = {}, {}
    print(f"seed {args.seed}")
    with tempfile.TemporaryDirectory() as tmp:
        both = Differential([str(Path(args.engine).resolve())], shlex.split(args.oracle), Path(tmp).resolve())
        done = 0
        while done < args.runs and time.time() < end:
            module = Module(random.Random(f"{args.seed}-{done}"), "M")
            ours, theirs, differ = both.differ(module)
            done += 1
            word = "not parsed" if ours.endswith("exit 150\n") else re.match(r"[^\]:\n]*\]?", theirs)[0]
            counts[word] = counts.get(word, 0) + 1
            if not differ:
                continue
            if "killed" in theirs or "disk left" in theirs + ours:
                print("stopped:", ours, theirs)
                break
            kind = ours[:20], theirs[:20]
            found[kind] = found.get(kind, 0) + 1
            if found[kind] > 5:
                continue
            shrink(module, kind, both.kind)
            ours, theirs = both.outcomes(module)
            kept = types_standard.ROOT / ".obj" / f"types-{args.seed}-{done - 1}.tla"
            kept.write_text(str(module))
            print(f"FAIL seed {args.seed}, module {done - 1}, kept as {kept.relative_to(types_standard.ROOT)}")
            print(module, "manyan:   " + ours.replace("\n", " "), "apalache: " + theirs.replace("\n", " "), sep="\n", flush=True)
        both.apalache.close()
    print(f"{done - sum(found.values())}/{done} modules have Apalache's outcome:", ", ".join(f"{n} {w}" for w, n in sorted(counts.items())))
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
