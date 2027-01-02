"""bench/compare.py fails a run slower than its base (#1768), and one whose -jit
ends unlike the default engine or takes more instructions than the base's -jit.
The engines and their times are made up, as a process's own time would blur a
10% change.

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


def run(report, ours, *options, jit_out="as TLC\n"):
    """compare.py on closure and log, each taking a second but ours on log,
    which takes the times in ours, one a run, then the last of them; its -jit
    prints jit_out on log."""
    times = list(ours)

    def once(command, path):
        if "-jit" in command:
            return 1.0, jit_out if path.stem == "log" else "as TLC\n"
        planted = command[0] == "ours" and path.stem == "log"
        return (times.pop(0) if len(times) > 1 else times[0]) if planted else 1.0, "as TLC\n"

    compare.once = once
    sys.argv = ["compare.py", "ours", "--tlc", "tlc", "--base", "base", "--only", "lo", "--runs", "2",
                "--report", str(report), *options]
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        status = compare.main()
    return status, out.getvalue()


def count(ours, jit=100):
    """run's instruction gate: ours takes ours instructions on log, with -jit
    jit, the base 100 on each."""
    def instructions(engine, path, *flags):
        return (jit if flags else ours) if engine.endswith("ours-ir") and path.stem == "log" else 100, "as TLC\n"
    compare.instructions = instructions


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
    # instructions on log, options, the exit status and the specs reported; its
    # time, 50% up, fails nothing where instructions are counted
    cases = [("5% more instructions", 105, (), 0, set()),
             ("6% more instructions", 106, (), 1, {"log"}),
             ("6% more, meant", 106, ("--allow-slower", "log"), 0, {"log"})]
    with tempfile.TemporaryDirectory() as tmp:
        for name, ours, options, status, specs in cases:
            count(ours)
            got, output = run(Path(tmp) / "report.md", [1.5], "--ir-engine", "ours-ir", "--ir-base", "base-ir", *options)
            named = set(re.findall(r"^(\w+) (?:takes|with)", output, re.M))
            if got != status or named != specs:
                print(f"bench_gate: {name}: exit {got}, not {status}; reported {named}, not {specs}\n{output}")
                failed = 1
    # -jit's instructions on log against the base's -jit, options, the exit
    # status and the specs reported; and -jit ending unlike the default engine
    cases = [("-jit 5% more instructions", 105, (), "as TLC\n", 0, set()),
             ("-jit 6% more instructions", 106, (), "as TLC\n", 1, {"log"}),
             ("-jit 6% more, meant", 106, ("--jit-allow-slower", "log"), "as TLC\n", 0, {"log"}),
             ("-jit 6% more, default's allowance", 106, ("--allow-slower", "log"), "as TLC\n", 1, {"log"}),
             ("-jit ends unlike the default", 100, (), "exit 1\n", 1, set())]
    with tempfile.TemporaryDirectory() as tmp:
        for name, jit, options, jit_out, status, specs in cases:
            count(100, jit)
            got, output = run(Path(tmp) / "report.md", [1.5], "--ir-engine", "ours-ir", "--ir-base", "base-ir", *options,
                              jit_out=jit_out)
            named = set(re.findall(r"^(\w+) takes \d+% more instructions with -jit", output, re.M))
            if got != status or named != specs:
                print(f"bench_gate: {name}: exit {got}, not {status}; reported {named}, not {specs}\n{output}")
                failed = 1
    print("bench_gate: " + ("failed" if failed else "passed"))
    return failed


if __name__ == "__main__":
    sys.exit(main())
