"""bench/compare.py fails a run slower than its base (#1768), with engines
that only sleep in place of TLC, the base and Manyan.

usage: bench_gate.py
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

COMPARE = Path(__file__).resolve().parent.parent / "bench/compare.py"
RUNS = 3


def engine(tmp, name, seconds, planted):
    """An engine taking seconds, and on the log spec planted: only its first
    runs where planted is (first, rest)."""
    first, rest = planted if isinstance(planted, tuple) else (planted, planted)
    count = tmp / (name + ".count")
    count.write_text("")
    path = tmp / name
    path.write_text(f"""#!/bin/sh
case "$*" in
*log*) echo >> {count}; if [ $(wc -l < {count}) -le {RUNS} ]; then sleep {first}; else sleep {rest}; fi ;;
*) sleep {seconds} ;;
esac
""")
    path.chmod(0o755)
    return str(path)


def run(tmp, base, ours, *options):
    """compare.py on closure and log, ours taking the time of ours on log."""
    tlc = engine(tmp, "tlc", 0, 0)
    was = engine(tmp, "base", base, base)
    now = engine(tmp, "ours", base, ours)
    done = subprocess.run([sys.executable, str(COMPARE), now, "--tlc", tlc, "--base", was, "--only", "lo",
                           "--runs", str(RUNS), "--report", str(tmp / "report.md"), *options], capture_output=True, text=True)
    return done.returncode, done.stdout


def main():
    # status, and the specs reported slower
    cases = [("unchanged", 0.5, (), 0, set()),
             ("10% slower in one spec", 0.55, (), 1, {"log"}),
             ("10% slower, meant", 0.55, ("--allow-slower", "log"), 0, {"log"}),
             ("slower once, not again", (0.55, 0.5), (), 0, set()),
             ("faster", 0.45, (), 0, set())]
    failed = 0
    with tempfile.TemporaryDirectory() as tmp:
        for name, ours, options, status, specs in cases:
            got, output = run(Path(tmp), 0.5, ours, *options)
            named = set(re.findall(r"^(\w+) with \d+ worker\(s\) is ", output, re.M))
            if got != status or named != specs:
                print(f"bench_gate: {name}: exit {got}, not {status}; slower {named}, not {specs}\n{output}")
                failed = 1
    print("bench_gate: " + ("failed" if failed else "passed"))
    return failed


if __name__ == "__main__":
    sys.exit(main())
