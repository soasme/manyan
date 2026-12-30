"""tests/fuzztla.py's file, without GitHub or a checker: what it would file
of a run's findings, and how. A finding new to the open issues is filed, with
its labels, in the next release's milestone; one whose signature an issue
has, by its marker or by its module checked again, is not; and past the cap,
none is.

usage: fuzztla_file.py"""
import argparse, contextlib, io, json, sys, tempfile, unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fuzztla  # noqa: E402
import tmpdirs  # noqa: E402,F401  (#1744)


def finding(n, constructs, exits=(12, 0)):
    return {"module": "---- MODULE M ----\n" + "\\* %d\n" % n * n + "====", "cfg": "INIT Init", "tlc_output": "",
            "manyan_output": "", "exits": list(exits), "campaign": "pbt", "entry": "e%d" % n, "seeds": "1",
            "signature": {"kind": "exit", "tlc": exits[0], "manyan": exits[1], "messages": ["", ""],
                          "constructs": constructs}}


FILED = {"kind": "exit", "tlc": 12, "manyan": 0, "messages": ["", ""], "constructs": ["SubBag"]}
CHECKED = {"kind": "exit", "tlc": 12, "manyan": 0, "messages": ["", ""], "constructs": ["TLCSet"]}
NEW = [finding(1, ["Cardinality"])] + [finding(n, ["Op%d" % n]) for n in range(10, 16)]
FINDINGS = NEW + [finding(2, ["SubBag"]), finding(3, ["TLCSet"])]   # each as an issue's


class File(unittest.TestCase):
    def file(self, create):
        with tempfile.TemporaryDirectory() as d:
            report = Path(d) / "found.json"
            report.write_text(json.dumps({"findings": FINDINGS}))
            a = argparse.Namespace(fuzztla=Path(d), manyan=Path("manyan"), tlc=Path("tlc"), reports=[report],
                                   repo="soasme/manyan", seconds=1, cap=5, create=create, versions="v", run="r")
            calls, out = [], io.StringIO()
            issues = [("#7", FILED, None), ("#8", None, ("---- MODULE M ----\n====", "INIT Init"))]
            with mock.patch.object(fuzztla, "known_issues", lambda repo: iter(issues)), \
                    mock.patch.object(fuzztla, "known_findings", lambda fz: iter([])), \
                    mock.patch.object(fuzztla, "signed", lambda c, m, cfg, s: {"signature": CHECKED}), \
                    mock.patch.object(fuzztla, "next_milestone", lambda repo: "0.36.0"), \
                    mock.patch.object(fuzztla.subprocess, "run", lambda cmd, **k: calls.append(cmd)), \
                    contextlib.redirect_stdout(out):
                fuzztla.file(a)
            return calls, out.getvalue()

    def test_dry_run(self):
        calls, out = self.file(create=False)
        self.assertEqual(calls, [])
        self.assertIn("labels fuzztla, bug, milestone 0.36.0", out)
        self.assertIn("== pbt: e2 is as #7", out)   # the issue's marker
        self.assertIn("== pbt: e3 is as #8", out)   # the issue's module, checked again
        filed = [line[3:] for line in out.splitlines() if line.startswith("== FuzzTLA: ")]
        self.assertEqual(filed, [fuzztla.title(f) for f in NEW[:5]])
        self.assertEqual(filed[0], "FuzzTLA: Manyan exits 0 where TLC exits 12 (Cardinality)")
        self.assertEqual(out.count("== over the cap of 5, not filed: "), 2)
        self.assertIn("5 would be filed (dry run)", out)
        for f in NEW[:5]:   # the marker the next run searches by
            self.assertIn("<!-- fuzztla %s -->" % json.dumps(f["signature"]), out)

    def test_create(self):
        calls, out = self.file(create=True)
        self.assertEqual(len(calls), 5)
        for cmd, f in zip(calls, NEW):
            self.assertEqual(cmd[:4], ["gh", "issue", "create", "-R"])
            self.assertEqual(cmd[cmd.index("--title") + 1], fuzztla.title(f))
            self.assertEqual([cmd[i + 1] for i, x in enumerate(cmd) if x == "--label"], ["fuzztla", "bug"])
            self.assertEqual(cmd[cmd.index("--milestone") + 1], "0.36.0")
        self.assertIn("5 filed", out)

    def test_next_milestone(self):
        titles = "0.37.0\nLater\n0.36.0\n0.36.10\n"
        run = lambda cmd, **k: mock.Mock(stdout=titles)
        with mock.patch.object(fuzztla.subprocess, "run", run):
            self.assertEqual(fuzztla.next_milestone("soasme/manyan"), "0.36.0")
        with mock.patch.object(fuzztla.subprocess, "run", lambda cmd, **k: mock.Mock(stdout="Later\n")):
            self.assertIsNone(fuzztla.next_milestone("soasme/manyan"))


if __name__ == "__main__":
    unittest.main()
