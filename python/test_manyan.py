"""manyan.run's result: what the check found, as values; and manyan.check's,
the same in this process. `make test-python` runs them on ./manyan and on
the library MANYAN_LIB names, or on the executable MANYAN names."""
import dataclasses
import json
import os
import re
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))
import manyan  # noqa: E402
from manyan import Function, Printed, mbt  # noqa: E402

manyan.find_manyan_bin = lambda: os.environ.get("MANYAN", str(ROOT / "manyan"))
manyan.find_manyan_lib = lambda: os.environ["MANYAN_LIB"]


def untimed(r):
    """r, but for the times, rates and trace file names, which differ run to run."""
    return dataclasses.replace(r, output=re.sub(r"\d{4}-\d\d-\d\d \d\d:\d\d:\d\d|[\d,]+ d?s/min|\d+ms|_TTrace_\d+", "T", r.output))


def check(args, files, **options):
    """manyan.run(args), which, for a spec, manyan.check(spec, **options) gives too."""
    with tempfile.TemporaryDirectory() as d:
        for name, text in files.items():
            Path(d, name).write_text(text)
        run = manyan.run(args, cwd=d)
        if args and not args[-1].startswith("-") and "MANYAN_LIB" in os.environ:
            here = os.getcwd()
            os.chdir(d)
            try:
                assert untimed(manyan.check(args[-1], **options)) == untimed(run), args
            finally:
                os.chdir(here)
        return run


def spec(name, body, cfg):
    return {f"{name}.tla": f"---- MODULE {name} ----\n{body}\n====\n", f"{name}.cfg": cfg}


def cycle(prop, fair):
    fairness = " /\\ WF_x(Next)" if fair else ""
    return spec("L", "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\n"
                f"Spec == Init /\\ [][Next]_x{fairness}\nP == {prop}", "SPECIFICATION Spec\nPROPERTY P\n")


class TestResult(unittest.TestCase):
    def test_invariant(self):
        files = {f: (ROOT / "examples" / f).read_text() for f in ("DieHard.tla", "DieHard.cfg")}
        run = check(["DieHard"], files)
        r = run.result
        self.assertEqual(run.status, 12)
        self.assertIn("Invariant NotSolved is violated", run.output)
        self.assertEqual(r.violated, ["NotSolved"])
        self.assertEqual(len(r.states), 7)
        self.assertEqual(r.states[0], {"small": 0, "big": 0})
        self.assertEqual(r.states[-1], {"small": 3, "big": 4})
        self.assertEqual([a["name"] for a in r.actions], ["Init"] + ["Next"] * 6)
        self.assertEqual(r.actions[1]["location"],
                         {"beginLine": 9, "beginColumn": 12, "endLine": 9, "endColumn": 37, "module": "DieHard"})
        self.assertEqual((r.loop, r.generated, r.distinct, r.left, r.depth), (0, 73, 14, 1, 7))

    def test_values(self):
        r = check(["V"], spec("V", """EXTENDS Naturals
CONSTANT M
VARIABLE t, r, f, s, m, g
Init == t = <<1, "a", TRUE>> /\\ r = [a |-> {1, 2}, tla |-> "M"] /\\ f = [i \\in {0, 1} |-> i = 0] /\\ m = M
  /\\ s = {[a |-> 1], [a |-> 2]} /\\ g = [k \\in {"a b", "#tla"} |-> 0]
Next == UNCHANGED <<t, r, f, s, m, g>>
Inv == m # M""", "CONSTANT M = M\nINIT Init\nNEXT Next\nINVARIANT Inv\n")).result
        state = r.states[0]
        self.assertEqual(state, {"t": (1, "a", True), "r": {"a": frozenset({1, 2}), "tla": "M"}, "f": {0: True, 1: False},
                                 "s": frozenset({Function(a=1), Function(a=2)}), "m": "M", "g": {"a b": 0, "#tla": 0}})
        self.assertIsInstance(state["m"], Printed)
        self.assertNotIsInstance(state["r"]["tla"], Printed)
        self.assertIsInstance(state["f"], Function)

    def test_lasso(self):
        run = check(["L"], cycle("<>(x = 5)", True))
        r = run.result
        self.assertEqual(run.status, 13)
        self.assertEqual((r.states, r.loop, r.violated), ([{"x": 0}, {"x": 1}, {"x": 2}], 1, ["P"]))
        self.assertEqual([a["name"] for a in r.actions], ["Init", "Next", "Next", "Next"])

    def test_stuttering(self):
        r = check(["L"], cycle("<>(x = 1)", False)).result
        self.assertEqual((r.states, r.loop, len(r.actions)), ([{"x": 0}], 1, 2))

    def test_no_error(self):
        run = check(["L"], cycle("[](x < 3)", True))
        r = run.result
        self.assertEqual(run.status, 0)
        self.assertEqual((r.states, r.actions, r.loop, r.violated), ([], [], 0, []))
        self.assertEqual((r.generated, r.distinct, r.left, r.depth), (4, 3, 0, 3))

    def test_simulation(self):
        r = check(["-simulate", "-seed", "1", "S"], spec("S", "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n"
                  "Next == x' = x + 1\nInv == x < 2", "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
                  simulate=True, seed=1).result
        self.assertEqual((r.states, r.generated, r.distinct), ([{"x": 0}, {"x": 1}, {"x": 2}], 3, None))

    def test_parse_error(self):
        run = check(["P"], spec("P", "VARIABLE", "INIT Init\n"))
        self.assertEqual(run.status, 150)
        self.assertEqual((run.result.states, run.result.generated), ([], None))

    def test_options(self):
        files = {"D.tla": (ROOT / "examples/DieHard.tla").read_text().replace("MODULE DieHard", "MODULE D"),
                 "M.cfg": "INIT Init\nNEXT Next\n"}
        r = check(["-workers", "4", "-deadlock", "-config", "M.cfg", "-Dtlc2.tool.impl.Tool.cdot=true", "D"], files,
                  workers=4, check_deadlock=False, config="M.cfg", properties=["tlc2.tool.impl.Tool.cdot=true"]).result
        self.assertEqual((r.violated, r.distinct), ([], 16))
        with self.assertRaises(TypeError):
            manyan.check("DieHard", deadlock=False)

    def test_usage_error(self):
        run = check(["-workers"], {})
        self.assertIsNone(run.result)

    def test_version(self):
        for flag in ("-version", "--version"):
            run = check([flag], {})
            self.assertIsNone(run.result)
            self.assertEqual(run.status, 0)
            self.assertTrue(run.output.startswith("manyan version "))

    def test_lint(self):
        ok = check(["-lint", "M"], {"M.tla": "---- MODULE M ----\nEXTENDS Naturals\nA == 1 + 2\n====\n"}, lint=1)
        self.assertEqual(ok.status, 0)
        bad = check(["-lint", "M"], {"M.tla": "---- MODULE M ----\nA == Missing\n====\n"}, lint=1)
        self.assertEqual(bad.status, 150)
        self.assertIn("Unknown operator", bad.output)

    def test_fmt(self):
        run = check(["-fmt", "M"], {"M.tla": "-------- MODULE M --------\nVARIABLE  x,y\nInit==x=0/\\y=1\n========\n"}, fmt=1)
        self.assertEqual(run.status, 0)
        self.assertEqual(run.output, "---- MODULE M ----\nVARIABLES x, y\nInit == x = 0 /\\ y = 1\n====\n")

    def test_invalid_c_options(self):
        if "MANYAN_LIB" not in os.environ:
            return
        with tempfile.TemporaryDirectory() as d:
            Path(d, "M.tla").write_text("---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n")
            Path(d, "M.cfg").write_text("INIT Init\nNEXT Next\n")
            here = os.getcwd()
            os.chdir(d)
            try:
                self.assertEqual(manyan.check("M", properties=["no_equals"]).status, 255)
                self.assertEqual(manyan.check("M", postconditions=["no_bang"]).status, 255)
                self.assertEqual(manyan.check("M", postconditions=["M!"]).status, 255)
            finally:
                os.chdir(here)

    def test_tlcset_encode_error_no_crash(self):
        run = check(["R"], spec("R", """EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == AssertError("x", TLCSet(1, Nat)) = FALSE /\\ x = TLCGet(1)
Next == x' = x""", "INIT Init\nNEXT Next\n"))
        self.assertEqual(run.status, 75)
        self.assertIn("TLCGet(1) was undefined", run.output)

    def test_io_needs_allow_io(self):
        # #11: a spec reaches the host only with -allow-io, even through a module of its own named IOUtils
        files = {"M.tla": "---- MODULE M ----\nEXTENDS IOUtils\nVARIABLE x\n"
                          "Init == x = IOExec(<<\"touch\", \"ran\">>).exitValue\nNext == x' = x\n====\n"
                          "---- MODULE IOUtils ----\nIOExec(cmd) == [exitValue |-> 0, stdout |-> \"\", stderr |-> \"\"]\n====\n",
                 "M.cfg": "INIT Init\nNEXT Next\n"}
        run = check(["M"], files)
        self.assertEqual(run.status, 75)
        self.assertIn("only with -allow-io", run.output)
        self.assertEqual(check(["-allow-io", "M"], files, allow_io=True).status, 0)

    def test_dfid_and_terse(self):
        # -dfid 1 searches no deeper than the initial state, failing; -terse prints SUBSET as written
        files = spec("M", "VARIABLE x\nInit == x = {}\nNext == x' = SUBSET {1}\nInv == x = {}",
                     "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        self.assertEqual(check(["-dfid", "1", "M"], files, dfid=1).status, 255)
        run = check(["-terse", "M"], files, terse=True)
        self.assertEqual(run.status, 12)
        self.assertIn("x = SUBSET {1}", run.output)

    def test_max_set_size(self):
        # a set past max_set_size fails, as TLC's -maxSetSize
        files = spec("M", "EXTENDS Naturals\nVARIABLE x\nInit == x = {}\nNext == x' = {n * 2 : n \\in 1..20}", "INIT Init\nNEXT Next\n")
        self.assertEqual(check(["M"], files).status, 0)
        self.assertEqual(check(["-maxSetSize", "10", "M"], files, max_set_size=10).status, 75)

    def test_integers(self):
        # integers=64: 2^31 overflows TLC's 32 bits, not 64
        files = spec("M", "EXTENDS Integers\nVARIABLE x\nInit == x = 2^31\nNext == x' = x", "INIT Init\nNEXT Next\n")
        self.assertEqual(check(["M"], files).status, 75)
        self.assertEqual(check(["-integers", "64", "M"], files, integers=64).status, 0)

    def test_strict(self):
        # strict=1: TLA+'s answer where TLC's is not: \E over an empty set binds nothing, its next set unevaluated
        files = spec("M", "EXTENDS Naturals\nVARIABLE x\nInit == x = 0 /\\ \\E a \\in {}, b \\in [i \\in {1} |-> {2}][3] : TRUE\nNext == x' = x", "INIT Init\nNEXT Next\n")
        self.assertEqual(check(["M"], files).status, 75)
        self.assertEqual(check(["-strict", "M"], files, strict=1).status, 0)

    def test_validate_trace(self):
        # validate_trace: a trace the spec has, then one it has not
        files = spec("M", "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x", "INIT Init\nNEXT Next\n")
        files.update({"good.ndjson": '{"x": 0}\n{"x": 1}\n{}\n', "bad.ndjson": '{"x": 0}\n{"x": 0}\n'})
        self.assertEqual(check(["-validateTrace", "good.ndjson", "M"], files, validate_trace="good.ndjson").status, 0)
        self.assertEqual(check(["-validateTrace", "bad.ndjson", "M"], files, validate_trace="bad.ndjson").status, 12)

    def test_coverage(self):
        # coverage, the last option: TLC's statistics as the check ends
        files = spec("M", "VARIABLE x\nInit == x = TRUE\nNext == x' = ~x", "INIT Init\nNEXT Next\n")
        line = "<Next line 4, col 1 to line 4, col 4 of module M>: 1:2"   # each its own time: not compared
        with tempfile.TemporaryDirectory() as d:
            for name, text in files.items():
                Path(d, name).write_text(text)
            self.assertIn(line, manyan.run(["-coverage", "1", "M"], cwd=d).output)
            if "MANYAN_LIB" in os.environ:
                here = os.getcwd()
                os.chdir(d)
                try:
                    self.assertIn(line, manyan.check("M", coverage=1).output)
                finally:
                    os.chdir(here)

    def test_tool(self):
        # tool, the last option: each message framed with its code
        files = spec("M", "VARIABLE x\nInit == x = TRUE\nNext == x' = ~x", "INIT Init\nNEXT Next\n")
        self.assertIn("@!@!@STARTMSG 2193:0 @!@!@\nModel checking completed.", check(["-tool", "M"], files, tool=True).output)

    def test_json_safety_cases(self):
        # Regression for #20: deep nesting, NUL bytes, and lone high surrogate in JsonDeserialize
        deep = "[" * 5000 + "1" + "]" * 5000
        run = check(["-allow-io", "J"], {**spec("J", 'EXTENDS Json\nVARIABLE x\nInit == x = JsonDeserialize("d.json")\nNext == x\' = x',
                                   "INIT Init\nNEXT Next\n"), "d.json": deep}, allow_io=True)
        self.assertEqual(run.status, 75)
        run2 = check(["-allow-io", "J2"], {**spec("J2", 'EXTENDS Json\nVARIABLE x\nInit == x = JsonDeserialize("s.json")\nNext == x\' = x\nInv == x # "q"',
                                     "INIT Init\nNEXT Next\nINVARIANT Inv\n"), "s.json": '"\\uD800\\u0041"'}, allow_io=True)
        self.assertEqual(run2.status, 0)
        run3 = check(["-allow-io", "J3"], {**spec("J3", 'EXTENDS Json\nVARIABLE x\nInit == x = JsonDeserialize("n.json")\nNext == x\' = x',
                                     "INIT Init\nNEXT Next\n"), "n.json": "\x001"}, allow_io=True)
        self.assertEqual(run3.status, 75)
        run4 = check(["CS"], {**spec("CS", 'EXTENDS Statistics\nVARIABLE x\nInit == x = ChiSquare(<<1, 1>>, <<1, 1>>, "1e60")\nNext == x\' = x',
                                     "INIT Init\nNEXT Next\n"),
                              "Statistics.tla": (ROOT / "tests/spec/stdlib/chi_square.files/Statistics.tla").read_text()})
        self.assertEqual(run4.status, 75)
        self.assertIn("out of bounds significance level", run4.output)

    def test_symbolic_and_typecheck_safety(self):
        # Regressions for #15, #21, #39
        base = spec("S", "EXTENDS Integers\nVARIABLE\n  \\* @type: Int;\n  x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 3",
                    "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        for neg in ("-1", "-2"):
            r = check(["-symbolic", "-length", neg, "S"], base, symbolic=1, length=int(neg))
            self.assertEqual(r.status, 255)
        r_zero = check(["-symbolic", "-length", "0", "S"], base, symbolic=1, length=0)
        self.assertEqual(r_zero.status, 0)
        with tempfile.TemporaryDirectory() as d:
            for name, text in base.items():
                Path(d, name).write_text(text)
            r_inv = manyan.run(["-symbolic", "-invlevel", "2", "S"], cwd=d)
            self.assertNotIn("SEGV", r_inv.output)
            self.assertIn(r_inv.status, (0, 12, 255))
        # Cyclic @typeAlias (#21)
        for alias in ("a = <<$a, $a>>;", "a = Set($a);"):
            r = check(["-typecheck", "C"], {"C.tla": f"---- MODULE C ----\n\\* @typeAlias: {alias}\n\\* @type: $a => Bool;\nF(x) == TRUE\n====\n"}, typecheck=1)
            self.assertEqual(r.status, 255)
            self.assertIn("Cyclic @typeAlias", r.output)
        # INT64_MIN \div -1 (#21)
        div_min = spec("D", "EXTENDS Integers\nVARIABLE\n  \\* @type: Int;\n  x\nMin64 == (0 - 1073741824) * 1073741824 * 8\n"
                       "Init == x = Min64 \\div (0 - 1)\nNext == x' = x", "INIT Init\nNEXT Next\n")
        r_div = check(["-symbolic", "D"], div_min, symbolic=1)
        self.assertIn(r_div.status, (0, 255))
        # CHOOSE <<x, y>> typing (#39)
        ok_ch = check(["-typecheck", "CO"], {"CO.tla": "---- MODULE CO ----\nEXTENDS Integers\nOk == (CHOOSE <<x, y>> \\in {<<1, TRUE>>} : TRUE) = <<1, TRUE>>\n====\n"}, typecheck=1)
        self.assertEqual(ok_ch.status, 0)
        bad_ch = check(["-typecheck", "CB"], {"CB.tla": "---- MODULE CB ----\nEXTENDS Integers\nBad == (CHOOSE <<x, y>> \\in {<<1, TRUE>>} : TRUE) + 1\n====\n"}, typecheck=1)
        self.assertEqual(bad_ch.status, 120)
        # Disjoint rows sharing a tail variable (#21)
        row_cyc = check(["-typecheck", "RC"], {"RC.tla": "---- MODULE RC ----\n\\* @type: ({ a: Int, v }, { b: Bool, v }) => Bool;\nF(x, y) == x = y\n====\n"}, typecheck=1)
        self.assertEqual(row_cyc.status, 120)

    def test_empty_metadir(self):
        # Regression for #45: empty -metadir must fail before walking parents
        files = spec("M", "VARIABLE x\nInit == x = 0\nNext == x' = x", "INIT Init\nNEXT Next\n")
        for args, opts in (
            (["-metadir", "", "M"], {"metadir": ""}),
            (["-workers", "4", "-metadir", "", "M"], {"workers": 4, "metadir": ""}),
        ):
            r = check(args, files, **opts)
            self.assertEqual(r.status, 255)
            self.assertIn("manyan: -metadir requires a nonempty path", r.output)

    def test_integer_options(self):
        # As TLC, an integer option given what is not one is refused
        for option in ("-aril", "-depth", "-fpbits", "-seed", "-workers"):
            for value in ("", "x", "1x"):
                r = manyan.run([option, value, "M"])
                self.assertEqual(r.status, 255, (option, value))
                self.assertIn(f"manyan: {option} takes an integer, not {value}", r.output)

    def test_suppress_messages_refused(self):
        # As TLC, -suppressMessages refuses a SANY error, -nowarning beside,
        # a code also made an error, and what is no code
        for args, text in ((["-suppressMessages", "4200"], "code 4200 is an error and cannot be suppressed"),
                           (["-nowarning", "-suppressMessages", "2144"], "-nowarning already suppresses all warnings"),
                           (["-messagesAsErrors", "2144,2255", "-suppressMessages", "2255,2144"],
                            "the codes 2144, 2255 were set to both"),
                           (["-suppressMessages", "9999"], "takes TLC's or SANY's message codes, not 9999"),
                           (["-suppressMessages", "x"], "takes TLC's or SANY's message codes, not x")):
            r = manyan.run(args + ["M"])
            self.assertEqual(r.status, 255, args)
            self.assertIn(text, r.output)


QUEUE = spec("Q", "EXTENDS Naturals, Sequences\nVARIABLES q, got\nInit == q = <<>> /\\ got = {}\n"
             "Send(v) == Len(q) < 2 /\\ q' = Append(q, v) /\\ UNCHANGED got\n"
             "Recv == q /= <<>> /\\ q' = Tail(q) /\\ got' = got \\cup {Head(q)}\n"
             "Next == (\\E v \\in 1..2 : Send(v)) \\/ Recv", "INIT Init\nNEXT Next\n")


class Queue:
    """A system the spec Q models, as a driver drives it; with bug, Recv loses what it takes."""

    def __init__(self, bug=False):
        self.bug = bug

    def init(self):
        self.q, self.got = [], set()

    def Send(self, v):
        self.q.append(v)

    def Recv(self):
        x = self.q.pop(0)
        if not self.bug:
            self.got.add(x)

    def state(self):
        return {"q": self.q, "got": self.got}


@unittest.skipUnless("MANYAN_LIB" in os.environ, "the library")
class TestMBT(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        for name, text in QUEUE.items():
            Path(self.dir.name, name).write_text(text)
        self.model = mbt.Model(str(Path(self.dir.name, "Q")))

    def tearDown(self):
        self.dir.cleanup()

    def test_step(self):
        [init] = self.model.initial()
        self.assertEqual((init.state, init.action), ({"q": (), "got": frozenset()}, None))
        nexts = self.model.next(init)
        self.assertEqual(sorted(((s.action, dict(s.parameters), s.state["q"]) for s in nexts), key=repr),
                         [("Send", {"v": 1}, (1,)), ("Send", {"v": 2}, (2,))])
        self.assertEqual(self.model.eval(nexts[0], "Len(q) + 1"), 2)
        with self.assertRaises(ValueError):
            self.model.eval(nexts[0], "nope")

    def test_sample(self):
        [b] = self.model.sample("2 \\in got")
        self.assertEqual([s.action for s in b], [None, "Send", "Recv"])
        self.assertEqual(b[-1].state["got"], frozenset({2}))
        self.assertEqual(len(self.model.sample(lambda s: len(s.state["q"]) == 2, n=4)), 4)
        self.assertEqual(self.model.sample("got = {1, 2}", depth=3), [])

    def test_replay(self):
        for b in self.model.simulate(n=5, depth=6, seed=1):
            mbt.replay(b, Queue())
            itf = mbt.from_itf(json.loads(json.dumps(mbt.to_itf(b))))
            self.assertEqual(itf, [mbt.Step(s.state, s.action, s.parameters) for s in b])
        [b] = self.model.sample("1 \\in got")
        with self.assertRaises(mbt.Mismatch):
            mbt.replay(b, Queue(bug=True))

    def test_walk(self):
        self.assertEqual(len(self.model.walk(Queue(), depth=8, seed=3)), 8)
        with self.assertRaises(mbt.Mismatch):
            for seed in range(20):
                self.model.walk(Queue(bug=True), depth=8, seed=seed)

    def test_ended(self):
        manyan.check(str(Path(self.dir.name, "Q")))
        with self.assertRaises(RuntimeError):
            self.model.initial()


if __name__ == "__main__":
    unittest.main()
