"""What each construct means, what is rejected, and where errors point."""

import os
import subprocess
import sys
from pathlib import Path

import pytest

from manyan_pyspec import SpecError, build, check, check_model

SPEC = """\
from Integers import *
x = Variable()
def Init():
    return x == 0

def Next():
    return unchanged(x)
"""


def test_constructs_mean_what_tla_says():
    run = check(SPEC + """
C = Constant(-1)
D = Constant({-2, 5})
E = Constant({set()})
S = Constant({1, 2, 3})

def Twice(n):
    return n * 2

@invariant
def Meaning():
    return (C == -1 and -2 in D and set() in E
            and (7, 8)[1] == 7
            and {"a": 1, "b": 2}["b"] == 2
            and {n for n in S if n > 1 if n < 3} == {2}
            and all(m == n * 2 + 1 for n in S for m in {Twice(n) + 1})
            and all(n > 1 for n in S if n != 1)
            and any(n == 3 for n in S if n > 2)
            and not any(n == 1 for n in S if n > 2)
            and 2 in S and 4 not in S
            and all(n > 0 for n in S if n > 1)
            and all(a < b for a, b in {(1, 2), (3, 4)})
            and case((C == 0, 1), other=2) == 2
            and -7 // 2 == -4 and -7 % 2 == 1)
""")
    assert run.status == 0, run.output


@pytest.mark.parametrize("source, line, col, message", [
    ("y += 1", 8, 1, "at a module's top level"),
    ("import os", 8, 1, "no module os"),
    ("class C: pass", 8, 1, "at a module's top level"),
    ("async def F(): return 1", 8, 1, "at a module's top level"),
    ("def F(): x = 1", 8, 10, "ends in `return`"),
    ("def F(): x += 1", 8, 10, "ends in `return`"),
    ("def F(): x.append(1)", 8, 10, "ends in `return`"),
    ("def F():\n    for y in x: pass\n    return 1", 9, 5, "before `return`"),
    ("def F():\n    while x: pass", 9, 5, "ends in `return`"),
    ("def F():\n    if x: return 1\n    return 2", 9, 5, "before `return`"),
    ("def F(p=1): return p", 8, 1, "plain names"),
    ("def F(*p): return p", 8, 1, "plain names"),
    ("@cache\ndef F(): return 1", 8, 2, "decorators"),
    ("def F(): return x is 0", 8, 17, "not `is`"),
    ("def F(): return 0 < x < 2", 8, 17, "chained"),
    ("def F(): return x / 2", 8, 17, "no /"),
    ("def F(): return {}", 8, 17, "set()"),
    ("def F(): return [x]", 8, 17, "List has no meaning"),
    ("def F(): return 1.5", 8, 17, "Constant has no meaning"),
    ("def F(): return None", 8, 17, "Constant has no meaning"),
    ("def F(): return (y := 1)", 8, 18, "NamedExpr has no meaning"),
    ("def F(): return x[0:1]", 8, 17, "no slices"),
    ("def F(): return {y + 1: y for y in x}", 8, 17, "the key is what is bound"),
    ("def F(): return {y: 1 for y in x if y}", 8, 17, "no `if`"),
    ("def F(): return all(x)", 8, 17, "write all"),
    ("def F(): return all(a for x.a in x)", 8, 27, "a name or a tuple"),
    ("def F(): return x.pop()", 8, 17, "no meaning in TLA+"),
    ("def F(): return F(p=1)", 8, 17, "no keywords"),
    ("def F(): return y_next", 8, 17, "not a variable"),
    ("def F(): return x()", 8, 17, "no definition x"),
    ("def F(p): return p()", 8, 18, "no definition p"),
    ("@invariant\ndef F(p): return p", 9, 1, "no parameters"),
    ("@temporal\ndef F(p): return p", 9, 1, "no parameters"),
    ("x = Variable()", 8, 1, "declared twice"),
    ("N = Constant(1)\nN = Constant(2)", 9, 1, "declared twice"),
    ("x = Constant(1)", 8, 1, "declared twice"),
    ("def F_next(): return 1", 8, 1, "primed"),
    ("def set(): return 1", 8, 1, "already has a meaning"),
    ("def F(): return Init", 8, 17, "call the definition"),
    ("N = Constant(x + 1)", 8, 14, "constant's value"),
    ("def F(: return 1", 8, 7, ""),
    ("def F(): return {(a, b) for a in x for b in x if a != b}", 8, 50, "of an earlier one"),
    ("def F(): return {b for a in x for b in a}", 8, 40, "of an earlier one"),
    ("def F(): return {(a, b): 1 for a in x for b in a}", 8, 48, "of an earlier one"),
])
def test_rejected(source, line, col, message):
    with pytest.raises(SpecError) as raised:
        build(SPEC + source)
    assert (raised.value.line, raised.value.col) == (line, col), raised.value
    assert message in raised.value.message


def test_columns_count_characters():
    with pytest.raises(SpecError) as raised:
        build(SPEC + 'def F(): return "é" is x')
    assert raised.value.col == 17


@pytest.mark.skipif(sys.version_info < (3, 15), reason="new syntax in Python 3.15")
def test_a_comprehension_does_not_unpack():
    with pytest.raises(SpecError, match="does not unpack") as raised:
        build(SPEC + "def F(): return {**x for x in x}")
    assert (raised.value.line, raised.value.col) == (8, 17)


@pytest.mark.parametrize("name", ["Init", "Next"])
def test_init_and_next_take_no_parameters(name):
    with pytest.raises(SpecError, match="no parameters") as raised:
        build(SPEC.replace(f"def {name}()", f"def {name}(p)"))
    assert (raised.value.line, raised.value.col) == ({"Init": 3, "Next": 6}[name], 1)


def test_missing_next():
    with pytest.raises(SpecError, match="def Next"):
        build("def Init(): return True")


@pytest.mark.parametrize("body, status, line, col", [
    ('x_next == x + "a"', 75, 7, 22),  # fails while TLC evaluates it
    ("x_next == Init(1)", 150, 7, 22),  # fails in Manyan's resolver
])
def test_manyan_errors_point_at_the_source(body, status, line, col):
    run = check(SPEC.replace("unchanged(x)", body))
    assert (run.status, run.at and run.at[1:3]) == (status, (line, col)), run.output


def test_a_constants_place_is_in_models_py(tmp_path):
    (tmp_path / "m.py").write_text(SPEC + "N = Constant()\n")
    listed = 'model("m", module="m", init="Init", next="Next", check_deadlock=False,\n      constants={"N": %s})\n'
    (tmp_path / "models.py").write_text("\n" * 40 + listed % 'ModelValue("n")')  # past the spec's last line
    assert check_model(tmp_path, "m").status == 0
    (tmp_path / "models.py").write_text("\n" * 40 + listed % "x + 1")
    with pytest.raises(SpecError, match="constant's value") as raised:
        check_model(tmp_path, "m")
    assert str(tmp_path / "models.py") in str(raised.value)
    assert (raised.value.line, raised.value.col) == (42, 23)


def test_an_instanced_modules_default_leaves_the_roots_constant(tmp_path):
    (tmp_path / "M.py").write_text("from Naturals import *\nN = Constant(5)\ny = Variable()\n")
    spec = """from Naturals import *
N = Constant(3)
y = Variable()
L = instance("M", N=7, y=y)
def Init(): return y == 0
def Next(): return y_next == y
@invariant
def Three(): return N == 3
"""
    assert build(spec, tmp_path / "R.py").check(check_deadlock=False).status == 0


def test_a_spec_too_deep_or_not_utf8_is_refused_where_it_is(tmp_path):
    deep = SPEC + "Big = 1" + " + 1" * 5000 + "\n"
    with pytest.raises(SpecError, match="nested too deeply") as raised:
        build(deep, tmp_path / "m.py")
    assert raised.value.line == deep.count("\n")
    (tmp_path / "lib.py").write_bytes(b"x = 1\n# \xff\n")
    with pytest.raises(SpecError, match="not UTF-8") as raised:
        build(SPEC + 'L = instance("lib")\n', tmp_path / "m.py")
    assert (raised.value.line, raised.value.col) == (2, 3)


def test_two_models_of_one_name_are_refused(tmp_path):
    (tmp_path / "models.py").write_text('model("m", module="m")\nmodel("m", module="m")\n')
    with pytest.raises(SpecError, match="the model m is declared twice") as raised:
        check_model(tmp_path, "m")
    assert raised.value.line == 2


def test_a_replacement_in_one_module(tmp_path):
    (tmp_path / "lib.py").write_text("from Naturals import *\nx = Variable()\nBound = 5\ndef Small():\n    return x < Bound\n")
    (tmp_path / "m.py").write_text(SPEC + 'Zero = 0\nL = instance("lib")\ndef Inv():\n    return L.Small()\n')
    listed = 'model("m", module="m", init="Init", next="Next", invariants=["Inv"], check_deadlock=False%s)\n'
    for replaced, status in (("", 0), (', replace={"lib": {"Bound": "Zero"}}', 12)):
        (tmp_path / "models.py").write_text(listed % replaced)
        assert check_model(tmp_path, "m", no_te_spec=1).status == status


def test_an_instanced_module_adds_nothing_to_the_model(tmp_path):
    lib = ("from Naturals import *\ny = Variable()\ndef Init():\n    return y == 0\ndef Next():\n    return y_next == (y + 1) % 3\n"
           "WF_vars(Next())\n@invariant\ndef Inv():\n    return y < 2\n")
    (tmp_path / "lib.py").write_text(lib)
    spec = ("from Naturals import *\nx = Variable()\ndef Init():\n    return x == 0\ndef Next():\n"
            "    return x_next == (x + 1) % 3\nL = instance(\"lib\", y=x)\n")
    for fairness in "", "WF_vars(Next())\n":
        (tmp_path / "m.py").write_text(spec + fairness)
        assert check(spec + fairness, tmp_path / "m.py", no_te_spec=1).status == 0


@pytest.mark.parametrize("name, kind", [("c", "constant"), ("v", "variable")])
def test_an_instance_has_no_name_for_what_it_substitutes(tmp_path, name, kind):
    (tmp_path / "lib.py").write_text("c = Constant()\nv = Variable()\n")
    with pytest.raises(SpecError, match=f"is a {kind} of lib") as raised:
        build(SPEC + f'L = instance("lib", c=1, v=x)\ndef F():\n    return L.{name}\n', tmp_path / "m.py")
    assert (raised.value.line, raised.value.col) == (10, 12), raised.value


def test_a_constant_that_is_an_operator(tmp_path):
    (tmp_path / "lib.py").write_text("Op = Constant(arity=2)\n")
    (tmp_path / "m.py").write_text(SPEC + "from lib import Op\ndef Plus(a, b):\n    return a + b\n"
                                   "def Inv():\n    return Op(x, 1) == 1\n")
    (tmp_path / "models.py").write_text('model("m", module="m", init="Init", next="Next", invariants=["Inv"],\n'
                                        '      check_deadlock=False, replace={"Op": "Plus"})\n')
    assert check_model(tmp_path, "m", no_te_spec=1).status == 0


def test_for_x_in_s_for_y_in_t_is_one_quantifier():
    run = check("""
x = Variable()
def Init():
    return x == (0, 0)

def Next():
    return x == (0, 0) and any(x_next == (a, b) for a in {1, 2} for b in {1, 2})

@invariant
def Mixed():
    return x != (1, 2) and x != (2, 1)
""", no_te_spec=1)
    assert "x = <<2, 1>>" in run.output, run.output  # two nested \\E reach <<1, 2>> first


def test_weak_and_strong_fairness_are_properties_of_a_model(tmp_path):
    (tmp_path / "m.py").write_text("""
from Naturals import *
x = Variable()
def Init():
    return x == 0

def Flip():
    return x < 2 and x_next == 1 - x

def Stop():
    return x == 0 and x_next == 2

def Next():
    return Flip() or Stop()

@temporal
def Weakly():
    return not (WF(x, Flip()) and WF(x, Stop())) or eventually(x == 2)

@temporal
def Strongly():
    return not (WF(x, Flip()) and SF(x, Stop())) or eventually(x == 2)
""")
    listed = 'model("m", module="m", init="Init", next="Next", properties=["%s"], check_deadlock=False)\n'
    for name, status in (("Weakly", 13), ("Strongly", 0)):
        (tmp_path / "models.py").write_text(listed % name)
        run = check_model(tmp_path, "m", no_te_spec=1)
        assert run.status == status, run.output


def test_a_view_is_what_tells_states_apart(tmp_path):
    (tmp_path / "m.py").write_text("""
from Naturals import *
x = Variable()
def Init():
    return x == 0

def Next():
    return x_next == (x + 1) % 4

def Parity():
    return x % 2
""")
    (tmp_path / "models.py").write_text('model("m", module="m", init="Init", next="Next", view="Parity", check_deadlock=False)\n')
    run = check_model(tmp_path, "m", no_te_spec=1)
    assert "2 distinct states found" in run.output, run.output


def test_command_line_prints_the_trace():
    root = Path(__file__).parent.parent
    done = subprocess.run([sys.executable, "-m", "manyan_pyspec", "specs/diehard.py"], cwd=root, capture_output=True, text=True,
                          env={**os.environ, "PYTHONPATH": os.pathsep.join(map(str, (root, root.parent.parent / "python")))})
    assert done.returncode == 12, done.stderr
    assert done.stdout.startswith("Invariant NotSolved is violated.\n")
    assert "State 7: BigToSmall, line 32\n  big = 4\n  small = 3\n" in done.stdout
