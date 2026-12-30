#!/usr/bin/env python3
"""Pinned results and time budgets of slow tlaplus/Examples models.

usage: examples_pins.py ENGINE --examples DIR [--library DIR]... [--slow]
                        [--only SUBSTRING] [--budget] [--rebudget LOG...]

Each model of examples_pins.json must give TLC's verdict (exit 0), distinct
states, states generated and depth with one worker, the same counts with four,
and the same distinct states under another fingerprint polynomial. A model
marked slow (over 10 s on CI's machine) runs with --slow only. A null count
is one the model draws at random, so none is compared.

A run over its model's budget fails, on CI (GITHUB_ACTIONS) or with --budget:
the budgets are of CI's machine. A budget is three times the median of the
model's runs with one worker there, so --rebudget takes the logs of three CI
runs (--slow) and writes the budgets and the slow marks from them.
"""
import argparse
import json
import os
import re
import statistics
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "bench"))
import examples  # noqa: E402
import spec_runner  # noqa: E402
import tmpdirs  # noqa: E402,F401  (#1744)

PINS = ROOT / "tests/examples_pins.json"
SLOW_SECONDS = 10
MEMORY_MB = 6000
TIMEOUT = 900  # seconds, where no budget is enforced
COUNTS = re.compile(r"^(\d+) states generated, (\d+) distinct states found", re.M)
DEPTH = re.compile(r"^The depth of the complete state graph search is (\d+)", re.M)
TIME = re.compile(r"^time (\S+) (\d+\.\d+)$", re.M)
RUNS = (("-workers 1", ["-workers", "1"]),
        ("-workers 4", ["-workers", "4"]),
        ("-fp 7", ["-workers", "1", "-fp", "7"]))


def rebudget(pins, logs):
    times = {}
    for log in logs:
        for name, seconds in TIME.findall(Path(log).read_text()):
            times.setdefault(name, []).append(float(seconds))
    for name, pin in pins.items():
        if len(times.get(name, [])) < 3:
            sys.exit(f"{name}: {len(times.get(name, []))} runs in the logs, 3 needed")
        median = statistics.median(times[name])
        pin["budget"] = max(1, round(3 * median))
        pin["slow"] = median > SLOW_SECONDS
    body = ",\n".join(f"  {json.dumps(n)}: {json.dumps(p)}" for n, p in pins.items())
    PINS.write_text("{\n" + body + "\n}\n")


def check(engine, name, pin, spec, libraries, enforce):
    """The model's failures, and the seconds its one-worker run took."""
    failures, seconds = [], None
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp) / "spec"
        examples.stage(spec, libraries, directory)
        module = pin["module"]
        for label, options in RUNS:
            if label != "-workers 1" and pin["distinct"] is None:
                continue
            command = [engine, *options, "-config", Path(name).name + ".cfg", module]
            limit = pin["budget"] if enforce else TIMEOUT
            took, output, code, killed = spec_runner.guarded(command, directory, limit, MEMORY_MB)
            if label == "-workers 1":
                seconds = took
            if enforce and took > pin["budget"]:
                failures.append(f"{label}: over budget: {took:.1f} s, budget {pin['budget']} s")
                break
            if killed:
                failures.append(f"{label}: {killed}")
                break
            counts, depth = COUNTS.findall(output), DEPTH.search(output)
            found = {"exit": code,
                     "generated": int(counts[-1][0]) if counts else 0,
                     "distinct": int(counts[-1][1]) if counts else 0,
                     "depth": int(depth[1]) if depth else 0}
            wanted = {"exit": 0, "depth": pin["depth"]}
            if pin["distinct"] is not None:
                wanted["distinct"] = pin["distinct"]
                if label != "-fp 7":
                    wanted["generated"] = pin["generated"]
            failures += [f"{label}: {key} {found[key]}, expected {value}"
                         for key, value in wanted.items() if found[key] != value]
    return failures, seconds


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("engine", nargs="?")
    parser.add_argument("--examples", type=Path)
    parser.add_argument("--library", action="append", default=[])
    parser.add_argument("--slow", action="store_true")
    parser.add_argument("--only", default="")
    parser.add_argument("--budget", action="store_true")
    parser.add_argument("--rebudget", nargs="+", metavar="LOG")
    args = parser.parse_args()
    pins = json.loads(PINS.read_text())
    if args.rebudget:
        rebudget(pins, args.rebudget)
        return 0
    engine = str(Path(args.engine).resolve())
    enforce = args.budget or os.environ.get("GITHUB_ACTIONS") == "true"
    failed = ran = 0
    for name, pin in pins.items():
        if args.only not in name or pin["slow"] and not args.slow:
            continue
        spec = args.examples / "specifications" / Path(name).parent
        failures, seconds = check(engine, name, pin, spec, args.library, enforce)
        ran += 1
        failed += bool(failures)
        print(f"time {name} {seconds:.2f}")
        for failure in failures:
            print(f"FAIL {name} {failure}", flush=True)
    print(f"total {ran - failed}/{ran}")
    return 1 if failed or not ran else 0


if __name__ == "__main__":
    sys.exit(main())
