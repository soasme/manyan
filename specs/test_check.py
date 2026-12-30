"""A directory of specs with a .tla and no config checks nothing: check.py must fail.
usage: test_check.py ENGINE"""
import subprocess
import sys
import tempfile
from pathlib import Path

CHECK = Path(__file__).resolve().parent / "check.py"


def run(root, engine):
    return subprocess.run([sys.executable, str(CHECK), engine, "--specs", str(root)], capture_output=True, text=True)


with tempfile.TemporaryDirectory() as tmp:
    (Path(tmp) / "feature").mkdir()
    (Path(tmp) / "feature" / "Feature.tla").write_text("---- MODULE Feature ----\n====\n")
    assert run(tmp, sys.argv[1]).returncode == 1, "a spec with no config passed"
with tempfile.TemporaryDirectory() as tmp:
    assert run(tmp, sys.argv[1]).returncode == 0, "no spec at all failed"
print("specs/test_check.py: passed")
