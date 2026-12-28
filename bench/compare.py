"""Time manyan against TLC on the specs in bench/ and write docs/benchmark.md.

usage: compare.py ENGINE --tlc "TLC CMD" [--runs N] [--only SUBSTRING]
                  [--base ENGINE [--base-name NAME]]

Each bench/NAME.tla holds a module and, after it, its configuration, as in
tests/spec. Each engine runs with one worker and with one per core; each
manyan run must print what TLC prints with one worker (TLC's own parallel
runs may not: their search order, so their depth, varies). The time is
the best wall-clock time of N runs.

With --base, an earlier release's binary, it and ENGINE run in turn, so both
meet the same machine at the same time, and a second table gives the change
in ENGINE's time. Two reports' times differ by the machines they ran on too.
"""
import argparse
import os
import platform
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests"))
import spec_runner  # noqa: E402

COUNTS = re.compile(r"^(\d+) states generated, (\d+) distinct states found", re.M)


def once(command, path):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp).resolve()
        spec_runner.stage(path, directory)
        start = time.perf_counter()
        done = subprocess.run(command + ["-config", path.stem + ".cfg", path.stem], cwd=directory,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        elapsed = time.perf_counter() - start
        return elapsed, spec_runner.normalize(done.stdout, directory) + f"exit {done.returncode}\n"


def measure(commands, path, runs):
    """[(best time, output)] of the commands, run in turn, runs times each."""
    best, output = [None] * len(commands), [""] * len(commands)
    for _ in range(runs):
        for i, command in enumerate(commands):
            elapsed, output[i] = once(command, path)
            best[i] = elapsed if best[i] is None else min(best[i], elapsed)
    return list(zip(best, output))


def machine():
    """The processor's name, where Linux says it: runners of one kind differ."""
    try:
        found = re.search(r"^model name\s*:\s*(.*)$", Path("/proc/cpuinfo").read_text(), re.M)
    except OSError:
        found = None
    return f" ({found.group(1)})" if found else ""


def change(base, ours, output, reference):
    """A row's cells for --base: its time, ours and the change; a base that
    does not print what TLC prints has no time to compare."""
    if output != reference:
        return f"- | {ours:.2f} | -"
    return f"{base:.2f} | {ours:.2f} | {(ours / base - 1) * 100:+.0f}%"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("engine")
    parser.add_argument("--tlc", required=True)
    parser.add_argument("--runs", type=int, default=10)
    parser.add_argument("--only", default="")
    parser.add_argument("--base")
    parser.add_argument("--base-name", default="base")
    args = parser.parse_args()
    engine = str(Path(args.engine).resolve())
    base = str(Path(args.base).resolve()) if args.base else None
    cores = os.cpu_count()
    rows, changes, failed = [], [], False
    for path in sorted((ROOT / "bench").glob("*.tla")):
        if args.only not in path.stem:
            continue
        tlc = args.tlc.split() + ["-metadir", spec_runner.metadir(), "-workers"]
        [(tlc1, reference)] = measure([tlc + ["1"]], path, args.runs)
        [(tlcn, _)] = measure([tlc + [str(cores)]], path, args.runs)
        engines = [engine] + ([base] if base else [])
        (ours1, ours1_out), *base1 = measure([[e] for e in engines], path, args.runs)
        (oursn, oursn_out), *basen = measure([[e, "-workers", str(cores)] for e in engines], path, args.runs)
        counts = COUNTS.search(reference)
        same = ours1_out == oursn_out == reference
        failed |= not same
        distinct = counts.group(2) if counts else "?"
        rows.append(f"| {path.stem} | {distinct} | {tlc1:.2f} | {ours1:.2f} | {tlc1 / ours1:.1f}x "
                    f"| {tlcn:.2f} | {oursn:.2f} | {tlcn / oursn:.1f}x |" + ("" if same else " output differs |"))
        print(rows[-1], flush=True)
        if base:
            (was1, was1_out), (wasn, wasn_out) = base1[0], basen[0]
            changes.append(f"| {path.stem} | {change(was1, ours1, was1_out, reference)} "
                           f"| {change(wasn, oursn, wasn_out, reference)} |")
            print(changes[-1], flush=True)
    report = ROOT / "docs/benchmark.md"
    head = report.read_text().split("<!-- results -->")[0] if report.exists() else "# Benchmark\n\n"
    against = ""
    if base:
        name = args.base_name
        against = (f"\nAgainst {name}, the two run in turn on the same machine:\n\n"
                   f"| spec | {name} | this | change | {name} ({cores}) | this ({cores}) | change |\n"
                   "|---|---:|---:|---:|---:|---:|---:|\n" + "\n".join(changes) + "\n")
    report.write_text(head + "<!-- results -->\n\n"
                      f"Measured on {platform.machine()} {platform.system()} {platform.release()}{machine()}, "
                      f"best of {args.runs} runs, wall-clock seconds, with 1 worker and with {cores}.\n\n"
                      f"| spec | distinct states | TLC | Manyan | speedup | TLC ({cores}) | Manyan ({cores}) | speedup |\n"
                      "|---|---:|---:|---:|---:|---:|---:|---:|\n"
                      + "\n".join(rows) + "\n" + against)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
