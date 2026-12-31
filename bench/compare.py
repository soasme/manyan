"""Time manyan against TLC on the specs in bench/ and write docs/benchmark.md.

usage: compare.py ENGINE --tlc "TLC CMD" [--runs N] [--only SUBSTRING]
                  [--base ENGINE [--base-name NAME] [--allow-slower NAMES]]
                  [--report FILE]

Each bench/NAME.tla holds a module and, after it, its configuration, as in
tests/spec. Each engine runs with one worker and with one per core; each
manyan run must print what TLC prints with one worker (TLC's own parallel
runs may not: their search order, so their depth, varies). The time is
the best wall-clock time of N runs.

With --base, an earlier release's binary, it and ENGINE run in turn, so both
meet the same machine at the same time, and a second table gives the change
in ENGINE's time. Two reports' times differ by the machines they ran on too.
A spec that takes SLOWER longer than the base's, and SLOWER_SECONDS more,
is measured again, and fails the run if it does both times, unless
--allow-slower, a comma-separated list, names it: a cost meant.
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

# Unchanged specs moved by at most 4% between releases on the hosted runner;
# the shortest ones, by a millisecond or two.
SLOWER, SLOWER_SECONDS = 0.08, 0.005
# Instructions are the same from run to run: more than this is the code's (#1775).
MORE = 0.05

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


def instructions(engine, path):
    """(the instructions cachegrind counts in one worker's run of engine on
    path, what it prints); more workers do not give stable counts."""
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp).resolve()
        spec_runner.stage(path, directory)
        log = directory / "cachegrind.log"
        done = subprocess.run(["valgrind", "--tool=cachegrind", "--cache-sim=no", "--cachegrind-out-file=/dev/null",
                               f"--log-file={log}", engine, "-workers", "1", "-config", path.stem + ".cfg", path.stem],
                              cwd=directory, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        count = int(re.search(r"I\s+refs:\s+([\d,]+)", log.read_text())[1].replace(",", ""))
        return count, spec_runner.normalize(done.stdout, directory) + f"exit {done.returncode}\n"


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


def slower(base, ours):
    return ours > base * (1 + SLOWER) and ours - base > SLOWER_SECONDS


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("engine")
    parser.add_argument("--tlc", required=True)
    parser.add_argument("--runs", type=int, default=10)
    parser.add_argument("--only", default="")
    parser.add_argument("--base")
    parser.add_argument("--base-name", default="base")
    parser.add_argument("--allow-slower", default="")
    parser.add_argument("--ir-engine", help="engine built for counting, without PGO")
    parser.add_argument("--ir-base", help="base built the same way: instructions then fail a run, not times")
    parser.add_argument("--report", type=Path, default=ROOT / "docs/benchmark.md")
    args = parser.parse_args()
    engine = str(Path(args.engine).resolve())
    base = str(Path(args.base).resolve()) if args.base else None
    ir = [str(Path(p).resolve()) for p in (args.ir_engine, args.ir_base) if p]
    if len(ir) == 1:
        parser.error("--ir-engine and --ir-base go together")
    counted, grown = [], []
    cores = os.cpu_count()
    rows, changes, failed = [], [], False
    slowed, allowed = [], set(filter(None, args.allow_slower.split(",")))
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
        if ir:
            (now, now_out), (was, was_out) = (instructions(e, path) for e in ir)
            failed |= now_out != reference
            comparable = was_out == reference
            counted.append(f"| {path.stem} | {was if comparable else '-'} | {now} | "
                           + (f"{(now / was - 1) * 100:+.1f}% |" if comparable else "- |"))
            print(counted[-1], flush=True)
            if comparable and now > was * (1 + MORE):
                grown.append((path.stem, (now / was - 1) * 100))
        if base:
            (was1, was1_out), (wasn, wasn_out) = base1[0], basen[0]
            changes.append(f"| {path.stem} | {change(was1, ours1, was1_out, reference)} "
                           f"| {change(wasn, oursn, wasn_out, reference)} |")
            print(changes[-1], flush=True)
            for workers, was, now, output in ((1, was1, ours1, was1_out), (cores, wasn, oursn, wasn_out)):
                if ir or output != reference or not slower(was, now):
                    continue
                flags = ["-workers", str(cores)] if workers > 1 else []
                (again, _), (base_again, _) = measure([[e, *flags] for e in engines], path, args.runs)
                if slower(base_again, again):
                    slowed.append((path.stem, workers, (now / was - 1) * 100, (again / base_again - 1) * 100))
                else:
                    print(f"{path.stem} with {workers} worker(s) was slower once, not again", flush=True)
    report = args.report
    head = report.read_text().split("<!-- results -->")[0] if report.exists() else "# Benchmark\n\n"
    against = ""
    if base:
        name = args.base_name
        against = (f"\nAgainst {name}, the two run in turn on the same machine:\n\n"
                   f"| spec | {name} | this | change | {name} ({cores}) | this ({cores}) | change |\n"
                   "|---|---:|---:|---:|---:|---:|---:|\n" + "\n".join(changes) + "\n")
    if ir:
        against += (f"\nInstructions (cachegrind, one worker, builds without PGO); more than {MORE:.0%} above "
                    f"{args.base_name}'s fails the run:\n\n| spec | {args.base_name} | this | change |\n"
                    "|---|---:|---:|---:|\n" + "\n".join(counted) + "\n")
    report.write_text(head + "<!-- results -->\n\n"
                      f"Measured on {platform.machine()} {platform.system()} {platform.release()}{machine()}, "
                      f"best of {args.runs} runs, wall-clock seconds, with 1 worker and with {cores}.\n\n"
                      f"| spec | distinct states | TLC | Manyan | speedup | TLC ({cores}) | Manyan ({cores}) | speedup |\n"
                      "|---|---:|---:|---:|---:|---:|---:|---:|\n"
                      + "\n".join(rows) + "\n" + against)
    for name, workers, percent, again in slowed:
        meant = name in allowed
        failed |= not meant
        print(f"{name} with {workers} worker(s) is {percent:.0f}% slower than {args.base_name}, {again:.0f}% measured again"
              + (", allowed" if meant else ""))
    for name, percent in grown:
        meant = name in allowed
        failed |= not meant
        print(f"{name} takes {percent:.0f}% more instructions than {args.base_name}" + (", allowed" if meant else ""))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
