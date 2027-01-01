"""An argument forced where no variable is assigned keeps no copy of the
state being generated (#2121): a check of tests/spec/checking's
argument_forced_in_empty_target takes fewer instructions than its twin,
argument_forced_in_assigned_target, which does the same work but for a copy
of the state, by what the copies cost. Instructions are counted by
cachegrind, so the same on each run; without valgrind the test is skipped.

usage: forced_ir.py ENGINE
"""
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import spec_runner

SPEC = Path(__file__).resolve().parent / "spec" / "checking"
COPIES = 1.01   # the twin takes at least this much more


def instructions(engine, name):
    with tempfile.TemporaryDirectory() as tmp:
        spec_runner.stage(SPEC / (name + ".tla"), Path(tmp))
        out = subprocess.run(["valgrind", "--tool=cachegrind", "--cache-sim=no", "--cachegrind-out-file=/dev/null", engine,
                              "-workers", "1", "-config", name + ".cfg", name], cwd=tmp, capture_output=True, text=True).stderr
    return int(re.search(r"I\s+refs:\s+([\d,]+)", out).group(1).replace(",", ""))


def main():
    if not shutil.which("valgrind"):
        print("forced_ir.py: skipped, no valgrind")
        return 0
    engine = str(Path(sys.argv[1]).resolve())
    empty = instructions(engine, "argument_forced_in_empty_target")
    assigned = instructions(engine, "argument_forced_in_assigned_target")
    print(f"forced_ir: {empty} instructions with no copy, {assigned} with one ({assigned / empty:.4f} times)")
    if assigned < empty * COPIES:
        print("forced_ir: a value forced where nothing is assigned is copying the state")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
