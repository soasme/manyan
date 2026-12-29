"""bench/compare.py fails a run slower than its base (#1768), with engines
that only sleep in place of TLC, the base and Manyan.

usage: bench_gate.py
"""
import subprocess
import sys
import tempfile
from pathlib import Path

COMPARE = Path(__file__).resolve().parent.parent / "bench/compare.py"


def run(tmp, base, ours, *options):
    engines = []
    for name, seconds in (("tlc", 0), ("base", base), ("ours", ours)):
        engine = tmp / name
        engine.write_text(f"#!/bin/sh\nsleep {seconds}\n")
        engine.chmod(0o755)
        engines.append(str(engine))
    tlc, was, now = engines
    done = subprocess.run([sys.executable, str(COMPARE), now, "--tlc", tlc, "--base", was, "--only", "counters",
                           "--runs", "3", "--report", str(tmp / "report.md"), *options], capture_output=True, text=True)
    return done.returncode, done.stdout


def main():
    cases = [("unchanged", 0.5, 0.5, (), 0),
             ("10% slower", 0.5, 0.56, (), 1),
             ("10% slower, meant", 0.5, 0.56, ("--allow-slower", "counters"), 0),
             ("faster", 0.56, 0.5, (), 0)]
    failed = 0
    with tempfile.TemporaryDirectory() as tmp:
        for name, base, ours, options, status in cases:
            got, output = run(Path(tmp), base, ours, *options)
            if got != status:
                print(f"bench_gate: {name}: exit {got}, not {status}\n{output}")
                failed = 1
    print("bench_gate: " + ("failed" if failed else "passed"))
    return failed


if __name__ == "__main__":
    sys.exit(main())
