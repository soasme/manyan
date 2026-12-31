"""The tests in tests/spec whose actions -jit must run as compiled code to the end.

usage: lowered.py ENGINE

A test with a line `\\* lowered: none given up` is checked with ENGINE (as
"./manyan -jit"), its build waited for, and MANYAN_LAYOUT_STATS: each
action it reports must be compiled, and none given up, the engine then
expanding it again. A line `\\* lowered: mixed` is that for the actions that
lower, and at least one that does not: the engine runs it beside the code. A change that makes -jit give up
passes the spec tests, whose reports are the engine's either way; it fails here. Exit 1 if
one does.
"""
import os
import re
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path

ACTION = re.compile(r"^layout action (\d+): lowered( and compiled)?, (\d+) ran, (\d+) given up \(last at (\d+)\)$", re.M)


NOT_LOWERED = re.compile(r"^layout action \d+: not lowered", re.M)


def failures(engine, path):
    text = path.read_text()
    module, _, cfg = text.partition("\n====\n")
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / path.name).write_text(module + "\n====\n")
        (Path(d) / (path.stem + ".cfg")).write_text(cfg)
        env = dict(os.environ, MANYAN_COMP_WAIT="1", MANYAN_JIT_AFTER="0", MANYAN_LAYOUT_STATS="1")
        p = subprocess.run([*engine, "-workers", "1", "-config", path.stem + ".cfg", path.name],
                           cwd=d, capture_output=True, text=True, timeout=300, env=env)
    actions = ACTION.findall(p.stderr)
    if not actions: return ["no action lowered"]
    if "\\* lowered: mixed" in text and not NOT_LOWERED.search(p.stderr): return ["every action lowered"]
    return [f"action {a}: {'compiled' if c else 'not compiled'}, {g} of {r} given up (last at {why})"
            for a, c, r, g, why in actions if not c or g != "0"]


def main():
    engine = shlex.split(sys.argv[1])
    engine[0] = os.path.abspath(engine[0]) if os.path.exists(engine[0]) else engine[0]   # it runs in a directory of the test's
    root = Path(__file__).resolve().parent / "spec"
    tests = sorted(p for p in root.rglob("*.tla") if re.search(r"\\\* lowered: (none given up|mixed)", p.read_text()))
    bad = 0
    for path in tests:
        found = failures(engine, path)
        for f in found: print(f"{path.relative_to(root)}: {f}")
        bad += bool(found)
    print(f"lowered {len(tests) - bad}/{len(tests)}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
