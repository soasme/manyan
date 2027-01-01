"""The type annotation standard's rules (docs/standards/types.md), and tests made from its operator table.

A rule is a paragraph `**Rn.** ...`; a row of the table of operators is
`Tn  (parameters)  expression  type  where it is undefined`, its columns
two spaces apart. A row is a test of itself: the definition
`Op(parameters) == expression` checks with the row's type, without the
warning that the type is too general; and with any one part of the type
changed, a type error.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STANDARD = ROOT / "docs/standards/types.md"
COMMUNITY = {"BagsExt", "FiniteSetsExt", "Folds", "Functions", "SequencesExt"}
APALACHE_FAILS = {"T2"}   # a decimal ends Apalache in an exception
COVERAGE = ROOT / "tests/typecheck/standard/coverage.txt"
TOKEN = re.compile(r"[A-Za-z_]\w*|->|=>|<<|>>|\S|\s+")


def rules():
    return re.findall(r"^\*\*(R\d+)\.\*\*", STANDARD.read_text(), flags=re.M)


def rows():
    """Each row of the table: its number, the modules its section names, parameters, expression and type."""
    modules = []
    for line in STANDARD.read_text().splitlines():
        if line.startswith("### "):
            modules = re.findall(r"`(\w+)`", line)
        elif re.match(r"T\d+  ", line):
            number, parameters, expression, scheme = re.split(r"\s{2,}", line)[:4]
            yield number, modules, "" if parameters == "()" else parameters, expression, scheme


def module(name, modules, parameters, expression, scheme):
    extends = f"EXTENDS {', '.join(modules)}\n" if modules else ""
    return f"---- MODULE {name} ----\n{extends}\\* @type: {scheme};\nOp{parameters} == {expression}\n====\n"


def stub(module):
    """A community module the table types, which Manyan wants beside the
    module: its operators, whose definitions do not matter."""
    operators = [f"{expression.partition('(')[0]}{parameters} == TRUE" for _, modules, parameters, expression, _ in rows() if module in modules]
    return module, "\n".join([f"---- MODULE {module} ----", *operators, "====", ""])


def mutants(scheme):
    """scheme with one part changed: a concrete type or a constructor for
    another, or one use of a variable told from its others, so that no
    choice of the variables gives the type back."""
    tokens = TOKEN.findall(scheme)
    text = lambda i, new, others=(), other=None: "".join(
        new if k == i else other if k in others else t for k, t in enumerate(tokens))
    solid = [i for i, t in enumerate(tokens) if not t.isspace()]
    after = dict(zip(solid, solid[1:]))
    before = dict(zip(solid[1:], solid))
    uses = {}
    for i in solid:
        t, following = tokens[i], tokens[after[i]] if i in after else ""
        if t in ("Set", "Seq"):
            yield text(i, "Seq" if t == "Set" else "Set")
        elif t == "->":
            yield text(i, "=>")
        elif t in ("Int", "Bool", "Str", "Real") or (re.fullmatch(r"[A-Z]+", t) and following != "("):
            yield text(i, "MUTANT")
        elif re.fullmatch(r"[a-z]", t) and following != ":":
            uses.setdefault(t, []).append(i)
    for variable, places in uses.items():
        if len(places) == 1:
            continue
        i = places[0]
        opens, closes = tokens[before[i]] if i in before else "", tokens[after[i]] if i in after else ""
        if opens == "|":
            new, other = "Mutant(Int)", "Other(Int)"
        elif opens in ",{" and closes == "}":
            new, other = "mutant: Int", "other: Int"
        else:
            new, other = "MUTANT", "OTHER"
        for i in places:
            yield text(i, new, places, other)


def table_tests():
    """(row, module name, text, modules beside it, whether it is well typed) for each test of the table."""
    for number, modules, parameters, expression, scheme in rows():
        stubs = [stub(m) for m in modules if m in COMMUNITY]
        yield number, number, module(number, modules, parameters, expression, scheme), stubs, True
        for k, mutant in enumerate(mutants(scheme), 1):
            name = f"{number}_{k}"
            yield number, name, module(name, modules, parameters, expression, mutant), stubs, False


def one_way():
    """The rules Annex A lists as tested one way."""
    return set(re.findall(r"^\| (R\d+) \|", STANDARD.read_text(), flags=re.M))


def coverage():
    """For each rule, its tests that are accepted and those that are not."""
    found = {rule: ([], []) for rule in rules()}
    for path in sorted(p for p in (ROOT / "tests").rglob("*.tla") if p.is_file()):
        covers = re.search(r"^\\\* covers: (R.*)$", path.read_text(errors="replace"), flags=re.M)
        for rule in re.split(r"[ ,]+", covers.group(1)) if covers else []:
            found[rule][not path.with_suffix(".out").read_text().endswith("exit 0\n")].append(path.stem)
    return found


def main():
    """Print the table of rules and their tests; fail if a rule lacks one, or the table is not the committed one (--bless writes it)."""
    found, alone, wrong = coverage(), one_way(), []
    lines = [f"{'rule':6}{'accepted':>9}{'rejected':>9}  tests"]
    for rule, (accepted, rejected) in found.items():
        names = " ".join(name.removeprefix(rule + "_") for name in accepted + rejected)
        lines.append(f"{rule:6}{len(accepted):9}{len(rejected):9}  {names}")
        if not accepted and not rejected:
            wrong.append(f"{rule} has no test")
        elif (not accepted or not rejected) != (rule in alone):
            wrong.append(f"{rule} is {'not ' if rule in alone else ''}tested one way, and Annex A says otherwise")
    numbers = [number for number, *_ in rows()]
    lines.append(f"{len(found)} rules, {sum(len(a) + len(r) for a, r in found.values())} tests; {len(numbers)} rows, each its own test")
    for names in list(found), numbers:
        if sorted(names, key=lambda n: int(n[1:])) != [f"{names[0][0]}{k}" for k in range(1, len(names) + 1)]:
            wrong.append(f"the numbers of the {names[0][0]} rules have a gap or a repetition")
    table = "\n".join(lines) + "\n"
    if "--bless" in sys.argv:
        COVERAGE.write_text(table)
    if not COVERAGE.exists() or COVERAGE.read_text() != table:
        wrong.append(f"{COVERAGE.relative_to(ROOT)} is stale: types_standard.py --bless")
    print(table, end="")
    for problem in wrong:
        print("FAIL", problem)
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
