"""bench/compare.py fails a run slower than its base (#1768). The engines and
their times are made up, as a process's own time would blur a 10% change.

usage: bench_gate.py
"""
import contextlib
import io
import re
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "bench"))
import compare  # noqa: E402


def run(report, ours, *options):
    """compare.py on closure and log, each taking a second but ours on log,
    which takes the times in ours, one a run, then the last of them."""
    times = list(ours)

    def once(command, path):
        planted = command[0] == "ours" and path.stem == "log"
        return (times.pop(0) if len(times) > 1 else times[0]) if planted else 1.0, "as TLC\n"

    compare.once = once
    sys.argv = ["compare.py", "ours", "--tlc", "tlc", "--base", "base", "--only", "lo", "--runs", "2",
                "--report", str(report), *options]
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        status = compare.main()
    return status, out.getvalue()


def main():
    compare.spec_runner.metadir = lambda: "meta"
    compare.Path.resolve = lambda self, strict=False: self   # the engines' names, as they are
    # ours' times on log, options, the exit status and the specs reported slower
    cases = [("unchanged", [1.0], (), 0, set()),
             ("10% slower in one spec", [1.1], (), 1, {"log"}),
             ("10% slower, meant", [1.1], ("--allow-slower", "log"), 0, {"log"}),
             ("slower once, not again", [1.1, 1.1, 1.0], (), 0, set()),
             ("faster", [0.9], (), 0, set())]
    failed = 0
    with tempfile.TemporaryDirectory() as tmp:
        for name, ours, options, status, specs in cases:
            got, output = run(Path(tmp) / "report.md", ours, *options)
            named = set(re.findall(r"^(\w+) with \d+ worker\(s\) is ", output, re.M))
            if got != status or named != specs:
                print(f"bench_gate: {name}: exit {got}, not {status}; slower {named}, not {specs}\n{output}")
                failed = 1
    print("bench_gate: " + ("failed" if failed else "passed"))
    return failed


if __name__ == "__main__":
    sys.exit(main())
