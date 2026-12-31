"""manyan.run's result: what the check found, as values; and manyan.check's,
the same in this process. `make test-python` runs them on ./manyan and on
the library MANYAN_LIB names, or on the executable MANYAN names."""
import dataclasses
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import unittest
import warnings
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))
import manyan  # noqa: E402
from manyan import Function, Printed, mbt  # noqa: E402

manyan.find_manyan_bin = lambda: os.environ.get("MANYAN", str(ROOT / "manyan"))
manyan.find_manyan_lib = lambda: os.environ["MANYAN_LIB"]


def untimed(r):
    """r, but for the times, rates and trace file names, which differ run to run,
    and the error, which only the library gives."""
    return dataclasses.replace(r, error=None, at=None, output=re.sub(r"\d{4}-\d\d-\d\d \d\d:\d\d:\d\d|[\d,]+ d?s/min|\d+ms|_TTrace_\d+", "T", r.output))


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

    def test_nul(self):
        """C would end a path or an option at a NUL byte (#1197)."""
        with self.assertRaisesRegex(ValueError, "null byte"):
            manyan.check("Spec\0x")
        with self.assertRaisesRegex(ValueError, "null byte"):
            manyan.check("Spec", config="M\0x.cfg")
        with self.assertRaisesRegex(ValueError, "null byte"):
            manyan.check("Spec", invariants=["x\0"])

    def test_locale(self):
        """run reads UTF-8 whatever the locale is (#1202)."""
        with tempfile.TemporaryDirectory() as d:
            for name, text in spec("U", 'VARIABLE x\nInit == x = "é"\nNext == UNCHANGED x\nInv == x = ""',
                                   "INIT Init\nNEXT Next\nINVARIANT Inv\n").items():
                Path(d, name).write_text(text, encoding="utf-8")
            done = subprocess.run([sys.executable, "-c", "import sys, manyan; manyan.find_manyan_bin = lambda: sys.argv[2]; assert manyan.run(['U'], cwd=sys.argv[1])"
                                   ".result.states == [{'x': '\\xe9'}]", d, manyan.find_manyan_bin()], capture_output=True, text=True,
                                  env={**os.environ, "LC_ALL": "C", "PYTHONUTF8": "0", "PYTHONCOERCECLOCALE": "0",
                                       "PYTHONPATH": str(Path(manyan.__file__).parent.parent)})
        self.assertEqual(done.returncode, 0, done.stderr)

    @unittest.skipUnless("MANYAN_LIB" in os.environ and hasattr(signal, "SIGALRM"), "needs the library and SIGALRM")
    def test_interrupt(self):
        """Ctrl-C's KeyboardInterrupt cancels check, with workers too, and the next check runs (#1196)."""
        wide = spec("W", "EXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y \\in 1..1000\n"
                         "Next == x' = x + 1 /\\ y' = y", "INIT Init\nNEXT Next\n")
        with tempfile.TemporaryDirectory() as d:
            for name, text in wide.items():
                Path(d, name).write_text(text)
            was = signal.signal(signal.SIGALRM, signal.default_int_handler)
            try:
                for workers in 1, 4:
                    began = time.monotonic()
                    signal.setitimer(signal.ITIMER_REAL, 1)
                    with self.assertRaises(KeyboardInterrupt):
                        manyan.check(Path(d, "W"), workers=workers, timeout=60, no_te_spec=1)
                    self.assertLess(time.monotonic() - began, 30)
                # and a signal another thread gets, as the kernel may give it (#1695)
                sender = threading.Timer(1, lambda: signal.pthread_kill(threading.get_ident(), signal.SIGALRM))
                began = time.monotonic()
                sender.start()
                with self.assertRaises(KeyboardInterrupt):
                    manyan.check(Path(d, "W"), timeout=60, no_te_spec=1)
                self.assertLess(time.monotonic() - began, 30)
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
                signal.signal(signal.SIGALRM, was)
        self.assertEqual(manyan.check(ROOT / "examples" / "DieHard", no_te_spec=1).status, 12)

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

    def test_simulation_depth_zero(self):
        # D-48: depth=0 is behaviors of the initial state alone, as -depth 0 and TLC; no depth is 100 steps
        files = spec("S", "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 2", "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        run = check(["-simulate", "num=2", "-depth", "0", "-seed", "1", "S"], files, simulate=True, traces=2, depth=0, seed=1)
        self.assertEqual((run.status, run.result.generated), (0, 1))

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

    def test_deep_expression_in_small_thread(self):
        # Specular D-24: a chain of 3000 + in a small thread, as a Rust thread's, is TLC's StackOverflowError, not a crash
        if "MANYAN_LIB" not in os.environ:
            return
        with tempfile.TemporaryDirectory() as d:
            Path(d, "M.tla").write_text("---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 1\nNext == x' = x\nInv == " + " + ".join(["1"] * 3000) + " > 0\n====\n")
            Path(d, "M.cfg").write_text("INIT Init\nNEXT Next\nINVARIANT Inv\n")
            here, out = os.getcwd(), []
            os.chdir(d)
            try:
                size = threading.stack_size(1 << 20)   # not 2 MB: glibc would reuse a finished 8 MB stack for it
                thread = threading.Thread(target=lambda: out.append(manyan.check("M")))
                thread.start(), thread.join()
                threading.stack_size(size)
            finally:
                os.chdir(here)
            self.assertEqual(out[0].status, 255)
            self.assertIn("StackOverflowError", out[0].output)

    def test_recursive_group_analysis_ends(self):
        # 60 operators defined in terms of each other: what each may do and its level are found once, where
        # they were found again along every path through the group (tla-py's translated models never ended).
        # TLC takes as long on this one, so it is no test of tests/spec.
        names = [f"F{i}" for i in range(60)]
        body = "EXTENDS Integers\nVARIABLE x\nRECURSIVE " + ", ".join(f"{f}(_)" for f in names) + "\n" + "".join(
            f"{f}(n) == IF n <= 0 THEN 0 ELSE {names[(i + 1) % 60]}(n - 1) + {names[(i + 2) % 60]}(n - 1)\n" for i, f in enumerate(names))
        body += "Init == x = 0\nNext == x < 2 /\\ x' = x + 1\nInv == x >= 0 \\/ F0(x) = 0"
        with tempfile.TemporaryDirectory() as d:
            for name, text in spec("G", body, "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n").items():
                Path(d, name).write_text(text)
            done = subprocess.run([manyan.find_manyan_bin(), "G"], cwd=d, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  text=True, timeout=60)
            self.assertEqual(done.returncode, 0, done.stdout)
            self.assertIn("3 distinct states found", done.stdout)

    def test_tlcset_encode_error_no_crash(self):
        run = check(["R"], spec("R", """EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == AssertError("x", TLCSet(1, Nat)) = FALSE /\\ x = TLCGet(1)
Next == x' = x""", "INIT Init\nNEXT Next\n"))
        self.assertEqual(run.status, 75)
        self.assertIn("the value of a variable contains Nat", run.output)   # the register keeps Nat, as TLC (#1349)

    def test_library_jar(self):
        # #135: a jar or zip of -DTLA-Library is searched as a directory, in order, its top-level modules only
        with tempfile.TemporaryDirectory() as d:
            module = lambda name, body: f"---- MODULE {name} ----\n{body}\n====\n"
            with zipfile.ZipFile(Path(d, "a.zip"), "w") as z:
                z.writestr("Helper.tla", module("Helper", "Val == 2"), zipfile.ZIP_DEFLATED)
            with zipfile.ZipFile(Path(d, "b.jar"), "w") as z:
                z.writestr("Helper.tla", module("Helper", "Val == 3"), zipfile.ZIP_STORED)
                z.writestr("Other.tla", module("Other", "OtherVal == TRUE\nPad == \"" + "ab" * 300 + '"'), zipfile.ZIP_DEFLATED)
                z.writestr("sub/Deep.tla", module("Deep", "D == 1"), zipfile.ZIP_DEFLATED)
            for name, text in {**spec("T", "EXTENDS Helper, Other\nVARIABLE x\nInit == x = Val\nNext == x' = x\nInv == x = 2 /\\ OtherVal",
                                      "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
                               **spec("U", "EXTENDS Deep\nVARIABLE x\nInit == x = D\nNext == x' = x", "INIT Init\nNEXT Next\n")}.items():
                Path(d, name).write_text(text)
            library = "-DTLA-Library=" + os.pathsep.join(["missing", "a.zip", "b.jar"])
            self.assertEqual(manyan.run([library, "T"], cwd=d).status, 0)
            run = manyan.run([library, "U"], cwd=d)
            self.assertEqual(run.status, 150)
            self.assertIn("Cannot find source file for module Deep", run.output)

    def test_library_jar_as_java(self):
        # Specular D-36: an archive read as Java's ZipFile: of two entries of a name the last, after a
        # script in front, and with an end record's signature in its comment
        with tempfile.TemporaryDirectory() as d:
            lib = lambda n: f"---- MODULE Lib ----\nLimit == {n}\n====\n"
            def jar(name, *limits, comment=b""):
                for n in limits:   # each appended, so a name may come twice
                    with warnings.catch_warnings(), zipfile.ZipFile(Path(d, name), "a") as z:
                        warnings.simplefilter("ignore")
                        z.writestr("Lib.tla", lib(n))
                        z.comment = comment
            jar("duplicate.jar", 2, 3)
            jar("signature.jar", 3, comment=b"its end record PK\5\6 named in the comment")
            jar("three.jar", 3)
            jar("two.jar", 2)
            Path(d, "script.jar").write_bytes(b"#!/bin/sh\nexec java -jar \"$0\" \"$@\"\n" + Path(d, "three.jar").read_bytes())
            for name, text in spec("M", "EXTENDS Naturals, Lib\nVARIABLE x\nInit == x = 0\nNext == x < Limit /\\ x' = x + 1\nInv == x <= 2",
                                   "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n").items():
                Path(d, name).write_text(text)
            for library in ["duplicate.jar", "signature.jar", "script.jar", "script.jar" + os.pathsep + "two.jar"]:
                self.assertEqual(manyan.run(["-DTLA-Library=" + library, "M"], cwd=d).status, 12, library)   # Lib's Limit 3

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

    def test_limits(self):
        body = ("EXTENDS Naturals\nCONSTANT N\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n"
                "Next == (x < N /\\ x' = x + 1 /\\ y' = y) \\/ (y < N /\\ y' = y + 1 /\\ x' = x)")
        with tempfile.TemporaryDirectory() as d:
            for name, text in {**spec("M", body, "INIT Init\nNEXT Next\nCONSTANT N = 100000\n"),
                               "small.cfg": "INIT Init\nNEXT Next\nCONSTANT N = 3\nCHECK_DEADLOCK FALSE\n"}.items():
                Path(d, name).write_text(text)
            path = os.path.join(d, "M")
            runs = [(manyan.run(["-timeout", "0.3", path]), 124), (manyan.run(["-memory", "100M", "-workers", "2", path]), 125)]
            if "MANYAN_LIB" in os.environ:   # each checked again after
                for options, status in [({"timeout": 0.3}, 124), ({"memory": 100 << 20, "workers": 2}, 125)]:
                    runs.append((manyan.check(path, **options), status))
                    after = manyan.check(path, config=os.path.join(d, "small.cfg"), timeout=60)
                    self.assertEqual((after.status, after.result.distinct), (0, 16), after.output)
            for r, status in runs:
                self.assertEqual(r.status, status, r.output)
                self.assertNotIn("No error", r.output)
                self.assertEqual((r.result.states, r.result.violated), ([], []))
                self.assertGreater(r.result.distinct, 1000)
                self.assertGreater(r.result.left, 0)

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
        words = {"-aril": "An integer for aril", "-depth": "An integer for trace length", "-fpbits": "An integer for fpbits",
                 "-seed": "An integer for seed", "-workers": "worker number or 'auto'"}
        for option, what in words.items():
            for value in ("", "x", "1x"):
                r = manyan.run([option, value, "M"])
                self.assertEqual(r.status, 1, (option, value))
                self.assertIn(f"Error: Error: {what} required. But encountered {value}\n", r.output)

    def test_tool_temporal_stages(self):
        # -tool frames the stages of temporal checking, as TLC does (#1279);
        # tests/spec_runner.py drops them
        with tempfile.TemporaryDirectory() as d:
            for name, text in cycle("<>(x = 5)", True).items():
                Path(d, name).write_text(text)
            out = manyan.run(["-tool", "L"], cwd=d).output
        codes = [int(c) for c in re.findall(r"STARTMSG (\d+):", out)]
        self.assertEqual([c for c in codes if c in (2212, 2189, 2192, 2116, 2267)], [2212, 2189, 2192, 2116, 2267])
        self.assertIn("Implied-temporal checking--satisfiability problem has 1 branches.\n", out)
        self.assertIn("Checking temporal properties for the complete state space with 3 total distinct states at (", out)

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
class TestIR(unittest.TestCase):
    def counter(self, fail=False):
        """examples/ir/counter.py's model; with fail, ASSUME 1 \\div 0 = 0 at line 7."""
        ir = manyan.IR()
        ir.module("Counter")
        ir.extends("Naturals")
        ir.add(ir.variable("x"), 0)
        ir.add(ir.define("Init", [], ir.op(ir.EQ, [ir.name("x"), ir.int(0)])), 0)
        nxt = ir.op(ir.EQ, [ir.op(ir.PRIME, [ir.name("x")]), ir.call("+", [ir.name("x"), ir.int(1)])])
        ir.add(ir.define("Next", [], nxt), 0)
        ir.add(ir.define("Inv", [], ir.call("<", [ir.name("x"), ir.int(3)])), 0)
        if fail:
            ir.locate(7, 8, 7, 14)
            div = ir.call("\\div", [ir.int(1), ir.int(0)])
            ir.add(ir.assume(None, ir.op(ir.EQ, [div, ir.int(0)])), 0)
        for kind, name in (ir.INIT, "Init"), (ir.NEXT, "Next"), (ir.INVARIANT, "Inv"):
            ir.model(kind, name)
        return ir

    def test_check(self):
        ir = self.counter()
        self.assertIsNone(ir.error)
        text = check(["-noTE", "Counter"], spec("Counter", "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n"
                                       "Inv == x < 3", "INIT Init\nNEXT Next\nINVARIANT Inv\n"), no_te_spec=1)
        run, where = ir.check(), r"line \d+, col \d+ to line \d+, col \d+"   # located nowhere here
        self.assertEqual(re.sub(where, "", untimed(run).output), re.sub(where, "", untimed(text).output))
        self.assertEqual(dataclasses.replace(run.result, actions=[]), dataclasses.replace(text.result, actions=[]))
        self.assertEqual(run.result.violated, ["Inv"])
        self.assertTrue(run.error.startswith("Invariant Inv is violated."))
        self.assertEqual(len(ir.check(invariants=["x < 2"]).result.states), 3)   # options as check's

    def test_int_past_64_bits(self):
        """An int past int64 is its numeral, never truncated (#294): TLC's error, or -strict's integer."""
        for v, inv in (2**70, ">"), (-2**70, "<"):
            ir = manyan.IR()
            ir.module("Big")
            ir.extends("Integers")
            ir.add(ir.variable("x"), 0)
            ir.add(ir.define("Init", [], ir.op(ir.EQ, [ir.name("x"), ir.int(v)])), 0)
            ir.add(ir.define("Next", [], ir.op(ir.EQ, [ir.op(ir.PRIME, [ir.name("x")]), ir.name("x")])), 0)
            ir.add(ir.define("Inv", [], ir.call(inv, [ir.name("x"), ir.int(-5 if v < 0 else 5)])), 0)
            for kind, name in (ir.INIT, "Init"), (ir.NEXT, "Next"), (ir.INVARIANT, "Inv"):
                ir.model(kind, name)
            self.assertIsNone(ir.error)
            self.assertEqual(ir.check(strict=True).status, 0)
            run = ir.check()
            self.assertEqual(run.status, 255)
            self.assertIn("TLC can't handle a number this big.", run.error)

    def test_error_at(self):
        run = self.counter(fail=True).check()
        self.assertEqual(run.status, 10)
        self.assertEqual(run.at, ("Counter", 7, 8, 7, 14))
        self.assertIn("The second argument of \\div is 0.", run.error)

    def test_located(self):
        ir = manyan.IR()
        ir.module("M")
        with ir.located(2, 1, 2, 9):
            with ir.located(2, 5, 2, 6):
                one = ir.int(1)
            self.assertEqual(ir.op(ir.EQ, [one]), 0)
        self.assertTrue(ir.error.endswith(" (at line 2, col 1)"), ir.error)

    def test_error_at_definition(self):
        """Where TLC's message names no place, at is the definition's."""
        head = "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 1 /\\ x' = x + 1\n"
        for body, config, status, line in (("Inv == x' = 0", "INVARIANT Inv", 76, 6),
                                           ("Inv(a) == a = 0", "INVARIANT Inv", 151, 6),
                                           ("Inv == TRUE", "INVARIANT Inv", 11, 5)):
            with self.subTest(status=status), tempfile.TemporaryDirectory() as d:
                for name, text in spec("D", head + body, f"INIT Init\nNEXT Next\n{config}\n").items():
                    Path(d, name).write_text(text)
                run = manyan.check(os.path.join(d, "D.tla"))
                self.assertEqual((run.status, run.at and run.at[:2]), (status, ("D", line)), run.output)

    def test_guards(self):
        """examples/ir/guards.py, a frontend of its own: its trace in its source's lines, and an error's line."""
        def guards(*source):
            with tempfile.TemporaryDirectory() as d:
                args = [os.path.join(d, "g")] if source else []
                if source:
                    Path(args[0]).write_text("\n".join(source))
                return subprocess.run([sys.executable, "-c", "import sys, manyan, runpy; lib = sys.argv.pop(1); "
                                       "manyan.find_manyan_lib = lambda: lib; runpy.run_path(sys.argv.pop(1), run_name='__main__')",
                                       os.environ["MANYAN_LIB"], str(ROOT / "examples/ir/guards.py"), *args], capture_output=True,
                                      text=True, env={**os.environ, "PYTHONPATH": str(ROOT / "python")}).stdout.splitlines()
        out = guards()
        self.assertEqual(len(out), 8)
        self.assertTrue(out[1].startswith("rule fill: ") and out[1].endswith("{'small': 3, 'big': 0}"))
        self.assertEqual(out[-1], "fails: check big != 4")
        out = guards("var x = 1", "rule up: x < 5 -> x := x + 1", "rule half: x > 1 -> x := 10 // (x - 2)", "check x < 9")
        self.assertEqual(out[-1], "fails: rule half: x > 1 -> x := 10 // (x - 2): The second argument of \\div is 0.")

    def test_error_at_search(self):
        """An error evaluating, which names no expression, at the innermost TLC was evaluating: its call stack's last."""
        files = spec("E", "EXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1 \\div x\nInv == TRUE", "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        with tempfile.TemporaryDirectory() as d:
            for name, text in files.items():
                Path(d, name).write_text(text)
            run = manyan.check(os.path.join(d, "E.tla"))
        self.assertEqual(run.at, ("E", 5, 14, 5, 21))   # 1 \div x

    def test_except(self):
        ir = manyan.IR()   # r = [a |-> "s"]; r' = [r EXCEPT !.a = "t\u00e9"]; Inv: r.a = "s"
        ir.module("R")
        ir.add(ir.variable("r"), 0)
        ir.add(ir.define("Init", [], ir.op(ir.EQ, [ir.name("r"), ir.record(["a"], [ir.string("s")])])), 0)
        nxt = ir.except_(ir.name("r"), [ir.path(["a"])], [ir.string("t\u00e9")])
        ir.add(ir.define("Next", [], ir.op(ir.EQ, [ir.op(ir.PRIME, [ir.name("r")]), nxt])), 0)
        ir.add(ir.define("Inv", [], ir.op(ir.EQ, [ir.field(ir.name("r"), "a"), ir.string("s")])), 0)
        for kind, name in (ir.INIT, "Init"), (ir.NEXT, "Next"), (ir.INVARIANT, "Inv"):
            ir.model(kind, name)
        self.assertEqual(ir.check().result.states, [{"r": {"a": "s"}}, {"r": {"a": "t\u00e9"}}])

    def test_more(self):
        ir = manyan.IR()   # tests/ir.c's more: a nested module, a label, a selector, \h2A, an AXIOM, a row
        ir.module("V"), ir.extends("Naturals")
        ir.nested("Inner"), ir.extends("Naturals"), ir.add(ir.constant("K", 0), 0)
        ir.add(ir.define("Twice", [], ir.label("lab", [], ir.call("*", [ir.int(2), ir.name("K")]))), 0)
        ir.end()
        ir.add(ir.instance("I", [], "Inner", ["K"], [ir.int(21)]), 0)
        ir.add(ir.constant("D", 1), 0)
        ir.add(ir.axiom(None, ir.bool(0)), 0)
        ir.add(ir.theorem(None, ir.assume_prove([ir.bool(1)], ir.bool(1))), 0)
        lab = ir.through(ir.through(ir.name("I"), "Twice", []), "lab", [])
        row = ir.op(ir.EQ, [ir.call("D", [ir.int(0)]), ir.int(5)])
        ir.add(ir.assume(None, ir.op(ir.AND, [ir.op(ir.EQ, [lab, ir.numeral("\\h2A")]), row])), 0)
        ir.assign_in(None, "D", [ir.int(0)], ir.int(5))
        run = ir.check()
        self.assertEqual((run.status, run.error), (0, None))

    def test_misuse(self):
        ir = manyan.IR()
        ir.module("M")
        one = ir.int(1)
        self.assertEqual(ir.op(ir.EQ, [one, one]), 0)
        self.assertIn("a part already", ir.error)
        run = ir.check()
        self.assertEqual((run.status, run.error), (255, ir.error))
        with self.assertRaises(ValueError):
            manyan.IR(2)


class TestOtel(unittest.TestCase):
    """manyan.otel: spans to the events of docs/standards/trace.md."""
    EXAMPLE = ROOT / "examples/trace"

    def span(self, i, name, start, parent=None, **attributes):
        s = {"spanId": i, "name": name, "startTimeUnixNano": str(start),
             "attributes": [{"key": k, "value": v} for k, v in attributes.items()]}
        return {**s, "parentSpanId": parent} if parent else s

    def export(self, node, *spans):
        return json.dumps({"resourceSpans": [{"resource": {"attributes": [{"key": "service.name", "value": {"stringValue": node}}]},
                                              "scopeSpans": [{"spans": list(spans)}]}]})

    def events(self, *exports, **rule):
        from manyan import otel
        return otel.events(exports, {"node": "service.name", "events": {"e": {"name": "E", **rule}}})

    def test_clocks_follow_nodes_and_parents(self):
        # b's parent is on node 1, through a span that is no event; node 2's clock is far behind
        made, dropped = self.events(self.export("1", self.span("a", "e", 900), self.span("x", "other", 950, "a")),
                                    self.export("2", self.span("b", "e", 5, "x"), self.span("c", "e", 6)))
        self.assertEqual(([(e["nid"], e["clock"]) for e in made], dropped), ([("1", 1), ("2", 2), ("2", 3)], 1))

    def test_values_and_partial_states(self):
        made, _ = self.events(self.export("1", self.span("a", "e", 1, n={"intValue": "7"}, l={"arrayValue": {"values": [{"boolValue": True}]}},
                                                             unused={"doubleValue": 0.5})),
                              state={"n": "n", "l": "l", "gone": "gone"}, fields={"who": "n"})
        self.assertEqual((made[0]["state"], made[0]["who"]), ({"n": 7, "l": [True]}, 7))

    def test_refused(self):
        from manyan import otel
        for exports, rule, says in [
                ([self.export("1", self.span("a", "e", 1), self.span("b", "e", 1))], {}, "start at the same time"),
                ([self.export("1", self.span("a", "e", 2), self.span("b", "e", 1, "a"))], {}, "disagree"),
                ([self.export("1", self.span("a", "e", 1, n={"doubleValue": 0.5}))], {"state": {"n": "n"}}, "none for"),
                ([self.export("1", self.span("a", "e", 1, n={"intValue": "1"}))], {"fields": {"_n": "n"}}, "not a name")]:
            with self.subTest(says=says), self.assertRaisesRegex(otel.TraceError, says):
                self.events(*exports, **rule)

    def test_command(self):
        """examples/trace's spans, as the command writes them."""
        run = subprocess.run([sys.executable, "-m", "manyan.otel", str(self.EXAMPLE / "mapping.json"), str(self.EXAMPLE / "spans.json")],
                             capture_output=True, text=True, env={**os.environ, "PYTHONPATH": str(ROOT / "python")})
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("4 events, 1 spans no rule matched", run.stderr)
        lines = [json.loads(x) for x in run.stdout.splitlines()]
        self.assertEqual([x["event"]["name"] for x in lines[1:]], ["Lock", "Unlock", "Lock", "Unlock"])
        self.trace = run.stdout

    @unittest.skipUnless("MANYAN_LIB" in os.environ, "the library")
    def test_validates(self):
        """The trace made of the spans is a behaviour of examples/trace's lock."""
        self.test_command()
        with tempfile.TemporaryDirectory() as d:
            for name in ("LockTrace.tla", "LockTrace.cfg", "TraceSpec.tla"):
                shutil.copy(self.EXAMPLE / name, d)
            for name in ("Json.tla", "IOUtils.tla"):
                shutil.copy(ROOT / "tests/spec/stdlib/trace_spec.files" / name, d)
            Path(d, "trace.ndjson").write_text(self.trace)
            run = subprocess.run([sys.executable, "-c", "import sys, manyan; lib = sys.argv[1]; manyan.find_manyan_lib = lambda: lib; "
                                  "run = manyan.check('LockTrace', allow_io=True); print(run.output); sys.exit(run.status)",
                                  os.environ["MANYAN_LIB"]], cwd=d, capture_output=True, text=True,
                                 env={**os.environ, "PYTHONPATH": str(ROOT / "python")})
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)


@unittest.skipUnless("MANYAN_LIB" in os.environ, "the library")
class TestConfigRecord(unittest.TestCase):
    def test_written_order(self):
        """TLCGet("config") lists its fields as made until normalized, as TLC
        does where a field it lacks is selected; its values vary by run."""
        with tempfile.TemporaryDirectory() as d:
            Path(d, "C.tla").write_text('---- MODULE C ----\nEXTENDS TLC\nASSUME TLCGet("config").depth = 0\n====\n')
            Path(d, "C.cfg").write_text("")
            run = manyan.check(str(Path(d, "C")))
        self.assertEqual(re.findall(r"(\w+) \|->", run.output), ["mode", "deadlock", "worker", "seed", "fingerprint", "install"])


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

    def test_error_in_a_filtered_set(self):   # #1296: its arena was a gone frame's
        Path(self.dir.name, "F.tla").write_text(
            "---- MODULE F ----\nEXTENDS Naturals\nVARIABLE x\n"
            'Init == x \\in {y \\in {1, 2} : y > "a"}\nNext == x\' = x\n====\n')
        Path(self.dir.name, "F.cfg").write_text("INIT Init\nNEXT Next\n")
        model = mbt.Model(str(Path(self.dir.name, "F")))
        for _ in range(2):
            with self.assertRaisesRegex(ValueError, "integer"):
                model.initial()

    def test_no_behavior_spec(self):   # #1296
        Path(self.dir.name, "A.tla").write_text("---- MODULE A ----\nASSUME TRUE\n====\n")
        Path(self.dir.name, "A.cfg").write_text("")
        with self.assertRaisesRegex(ValueError, "no behavior specification"):
            mbt.Model(str(Path(self.dir.name, "A"))).initial()

    def test_ended(self):
        manyan.check(str(Path(self.dir.name, "Q")))
        with self.assertRaises(RuntimeError):
            self.model.initial()


if __name__ == "__main__":
    unittest.main()
