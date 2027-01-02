"""Time manyan against TLC on the specs in bench/ and write docs/benchmark.md.

usage: compare.py ENGINE --tlc "TLC CMD" [--runs N] [--only SUBSTRING]
                  [--base ENGINE [--base-name NAME] [--allow-slower NAMES]]
                  [--ir-engine ENGINE --ir-base ENGINE [--jit-allow-slower NAMES]]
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

-jit is measured on every spec too, as a user runs it with no more than -jit:
MANYAN_JIT_AFTER and MANYAN_COMP_WAIT are removed from the environment. It
must reach ENGINE's verdict and counts, with each number of workers. The
report's -jit section gives its time and instructions against ENGINE's and
the base's -jit, and the geometric means of the ratios. With --ir-base, a
spec whose -jit takes more than MORE instructions than the base's -jit fails
the run, unless --jit-allow-slower names it.
"""
import argparse
import math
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
VERDICT = re.compile(r"^(Model checking completed\..*|Error: .*|exit \d+)$", re.M)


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


def verdict(output):
    """What -jit must print as the default engine does: how the check ended,
    and its counts."""
    return VERDICT.findall(output), COUNTS.findall(output)


def instructions(engine, path, *flags):
    """(the instructions cachegrind counts in one worker's run of engine,
    with flags, on path, what it prints); more workers do not give stable
    counts."""
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp).resolve()
        spec_runner.stage(path, directory)
        log = directory / "cachegrind.log"
        done = subprocess.run(["valgrind", "--tool=cachegrind", "--cache-sim=no", "--cachegrind-out-file=/dev/null",
                               f"--log-file={log}", engine, *flags, "-workers", "1", "-config", path.stem + ".cfg", path.stem],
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


def geomean(ratios):
    return f"{math.exp(sum(map(math.log, ratios)) / len(ratios)):.2f}x" if ratios else "-"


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
    parser.add_argument("--jit-allow-slower", default="")
    parser.add_argument("--report", type=Path, default=ROOT / "docs/benchmark.md")
    args = parser.parse_args()
    engine = str(Path(args.engine).resolve())
    base = str(Path(args.base).resolve()) if args.base else None
    ir = [str(Path(p).resolve()) for p in (args.ir_engine, args.ir_base) if p]
    if len(ir) == 1:
        parser.error("--ir-engine and --ir-base go together")
    counted, grown = [], []
    jit_timed, jit_counted, jit_grown = [], [], []
    ratios = {key: ([], []) for key in ("wall1", "walln", "ins")}   # -jit over the default engine, over the base's -jit
    for var in ("MANYAN_JIT_AFTER", "MANYAN_COMP_WAIT"):
        os.environ.pop(var, None)
    cores = os.cpu_count()
    rows, changes, failed = [], [], False
    slowed, allowed = [], set(filter(None, args.allow_slower.split(",")))
    jit_allowed = set(filter(None, args.jit_allow_slower.split(",")))
    for path in sorted((ROOT / "bench").glob("*.tla")):
        if args.only not in path.stem:
            continue
        tlc = args.tlc.split() + ["-metadir", spec_runner.metadir(), "-workers"]
        [(tlc1, reference)] = measure([tlc + ["1"]], path, args.runs)
        [(tlcn, _)] = measure([tlc + [str(cores)]], path, args.runs)
        engines = [engine] + ([base] if base else [])
        variants = [[], ["-jit"]]
        (ours1, ours1_out), (jit1, jit1_out), *base1 = measure([[e, *v] for e in engines for v in variants], path, args.runs)
        (oursn, oursn_out), (jitn, jitn_out), *basen = measure(
            [[e, *v, "-workers", str(cores)] for e in engines for v in variants], path, args.runs)
        counts = COUNTS.search(reference)
        same = ours1_out == oursn_out == reference
        failed |= not same
        ends_alike = verdict(jit1_out) == verdict(jitn_out) == verdict(ours1_out)
        failed |= not ends_alike
        distinct = counts.group(2) if counts else "?"
        rows.append(f"| {path.stem} | {distinct} | {tlc1:.2f} | {ours1:.2f} | {tlc1 / ours1:.1f}x "
                    f"| {tlcn:.2f} | {oursn:.2f} | {tlcn / oursn:.1f}x |" + ("" if same else " output differs |"))
        print(rows[-1], flush=True)
        row = f"| {path.stem} | {ours1:.2f} | {jit1:.2f} | {jit1 / ours1:.2f}x | {oursn:.2f} | {jitn:.2f} | {jitn / oursn:.2f}x |"
        ratios["wall1"][0].append(jit1 / ours1)
        ratios["walln"][0].append(jitn / oursn)
        if base:
            for key, ours, (was, out) in (("wall1", jit1, base1[1]), ("walln", jitn, basen[1])):
                comparable = verdict(out) == verdict(ours1_out)
                row += f" {was:.2f} | {ours / was:.2f}x |" if comparable else " - | - |"
                if comparable:
                    ratios[key][1].append(ours / was)
        jit_timed.append(row + ("" if ends_alike else " verdict or counts differ |"))
        print(jit_timed[-1], flush=True)
        if ir:
            (now, now_out), (was, was_out) = (instructions(e, path) for e in ir)
            (jit_now, jit_now_out), (jit_was, jit_was_out) = (instructions(e, path, "-jit") for e in ir)
            failed |= verdict(jit_now_out) != verdict(now_out)
            comparable = verdict(jit_was_out) == verdict(now_out)
            jit_counted.append(f"| {path.stem} | {now} | {jit_now} | {jit_now / now:.2f}x | "
                               + (f"{jit_was} | {jit_now / jit_was:.2f}x |" if comparable else "- | - |"))
            print(jit_counted[-1], flush=True)
            ratios["ins"][0].append(jit_now / now)
            if comparable:
                ratios["ins"][1].append(jit_now / jit_was)
                if jit_now > jit_was * (1 + MORE):
                    jit_grown.append((path.stem, (jit_now / jit_was - 1) * 100))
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
    name = args.base_name
    over = f" | {name} -jit | -jit/{name} -jit" if base else ""
    overn = f" | {name} -jit ({cores}) | -jit/{name} -jit ({cores})" if base else ""
    trail = "---:|---:|" if base else ""
    jit = (f"\n## -jit\n\n"
           f"`-jit` as a user runs it with no more than the flag: MANYAN_JIT_AFTER and MANYAN_COMP_WAIT unset, so "
           f"a build waits until the check has run twice as long as cc takes, and the check goes on meanwhile. "
           f"Each -jit run prints the default engine's verdict and counts, or the run fails. "
           f"Wall-clock seconds, best of {args.runs} runs, with 1 worker and with {cores}; a ratio below 1 is -jit faster.\n\n"
           f"| spec | default | -jit | -jit/default | default ({cores}) | -jit ({cores}) | -jit/default ({cores}){over}{overn} |\n"
           f"|---|---:|---:|---:|---:|---:|---:|{trail * 2}\n" + "\n".join(jit_timed) + "\n")
    if ir:
        jit += (f"\nInstructions (cachegrind, one worker, builds without PGO, the same environment); more than {MORE:.0%} "
                f"above {name}'s -jit fails the run:\n\n| spec | default | -jit | -jit/default | {name} -jit | -jit/{name} -jit |\n"
                "|---|---:|---:|---:|---:|---:|\n" + "\n".join(jit_counted) + "\n")
    summary = (f"-jit over the default engine and over {name}'s -jit, geometric mean of {len(jit_timed)} specs: "
               + "; ".join(f"{label} {geomean(ratios[key][0])} and {geomean(ratios[key][1])}"
                           for label, key in (("wall, 1 worker", "wall1"), (f"wall, {cores} workers", "walln"),
                                              ("instructions", "ins"))) + ".")
    print(summary)
    report.write_text(head + "<!-- results -->\n\n"
                      f"Measured on {platform.machine()} {platform.system()} {platform.release()}{machine()}, "
                      f"best of {args.runs} runs, wall-clock seconds, with 1 worker and with {cores}.\n\n"
                      f"| spec | distinct states | TLC | Manyan | speedup | TLC ({cores}) | Manyan ({cores}) | speedup |\n"
                      "|---|---:|---:|---:|---:|---:|---:|---:|\n"
                      + "\n".join(rows) + "\n" + against + jit + "\n" + summary + "\n")
    for name, workers, percent, again in slowed:
        meant = name in allowed
        failed |= not meant
        print(f"{name} with {workers} worker(s) is {percent:.0f}% slower than {args.base_name}, {again:.0f}% measured again"
              + (", allowed" if meant else ""))
    for name, percent in jit_grown:
        meant = name in jit_allowed
        failed |= not meant
        print(f"{name} takes {percent:.0f}% more instructions with -jit than {args.base_name}'s -jit"
              + (", allowed" if meant else ""))
    for name, percent in grown:
        meant = name in allowed
        failed |= not meant
        print(f"{name} takes {percent:.0f}% more instructions than {args.base_name}" + (", allowed" if meant else ""))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
