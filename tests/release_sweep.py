#!/usr/bin/env python3
"""Two builds of manyan on every tests/spec model, as before or after a release.

usage: release_sweep.py OLD NEW FINDINGS [JOBS]
       release_sweep.py --check [--bless] NEW

The first runs each model with OLD and NEW: with no options, with -workers 4,
and with its own options. It writes to FINDINGS a JSON line for each run that
crashes, hangs, takes over twice NEW's time or answers otherwise, run thrice.

--check reruns the runs that sweep found between releases and `make test-spec`
does not make, listed with what they must print in release_sweep.json (--bless
writes it from NEW). It needs no Java. The other runs the sweep of 0.36.9
flagged are test-spec's own.
"""
import json
import re
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import spec_runner
import tmpdirs  # noqa: E402,F401  (#1744)

ROOT = spec_runner.ROOT
EXPECTED = ROOT / "tests/release_sweep.json"
LIMIT, MEMORY = 60, 2000
# What TLCGet("config") holds that differs from run to run or box to box.
VARYING = re.compile(r'\b(install|seed|fingerprint) \|->\s+"[^"]*"')   # a long one goes on its own line


def run(binary, path, args):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp).resolve()
        spec_runner.stage(path, directory)
        given = directory / (path.stem + ".in")
        stdin = given if given.exists() else directory / (path.stem + ".cfg")
        config = [] if "-config" in args else ["-config", path.stem + ".cfg"]
        seconds, output, status, killed = spec_runner.guarded(
            [binary, *args, *config, path.stem], directory, LIMIT, MEMORY, input=stdin.read_bytes())
        text = spec_runner.normalize(output, directory)
        text = re.sub(r"\d{4}-\d\d-\d\d \d\d:\d\d:\d\d", "T", text)
        text = re.sub(r"_TTrace_\d+", "_TTrace_N", text)
        return {"s": round(seconds, 2), "status": status, "killed": killed, "output": VARYING.sub(r'\1 |-> "?"', text)}


def answer(args, r):
    """What two runs must agree on. Where threads pick the counterexample, or
    a simulation its behaviors, that is less than all of the output."""
    if "-simulate" in args or "-generate" in args:
        return [r["status"]]
    if "-workers" in args and r["status"] != 0:
        first = next((line for line in r["output"].splitlines() if line.startswith("Error: ")), "")
        return [r["status"], re.sub(r"\d+", "N", first)]
    return [r["status"], r["output"]]


def judge(args, old, new):
    """Why the run old is wrong beside new; None if it is not."""
    if isinstance(old["status"], int) and old["status"] < 0 and not old["killed"] and old["status"] != new["status"]:
        return "crash"
    if old["killed"] or new["killed"]:
        if old["killed"] and new["killed"]:
            return None
        return "main-killed" if new["killed"] else "hang" if old["killed"] == f"over {LIMIT} s" else old["killed"]
    if old["s"] > 2 * new["s"] and old["s"] - new["s"] > 3:
        return "slow"
    return None if answer(args, old) == answer(args, new) else "answer"


def sweep(old, new, findings, jobs):
    def check(job):
        path, name, args = job
        a, b = run(old, path, args), run(new, path, args)
        why = judge(args, a, b)
        if why is None:
            return None
        again = [(run(old, path, args), run(new, path, args)) for _ in range(2)]
        return {"test": str(path.relative_to(ROOT)), "variant": name, "args": args, "why": why,
                "again": [judge(args, x, y) for x, y in again],
                "steady": all(answer(args, y) == answer(args, b) for _, y in again),
                "old": {**a, "output": a["output"][-1500:]}, "new": {**b, "output": b["output"][-1500:]}}

    runs = []
    for path in sorted((ROOT / "tests/spec").glob("*/*.tla")):
        own = spec_runner.options(path)
        config = own[own.index("-config"):][:2] if "-config" in own else []
        runs += [(path, "plain", config), (path, "w4", config + ["-workers", "4"])]
        if own and own != config:
            runs.append((path, "own", own))
    found = 0
    with ThreadPoolExecutor(jobs) as pool, open(findings, "w") as out:
        for done, r in enumerate(pool.map(check, runs), 1):
            if r:
                found += 1
                out.write(json.dumps(r) + "\n")
                out.flush()
            if done % 500 == 0:
                print(done, "of", len(runs), "found", found, flush=True)
    print(len(runs), "runs, found", found)


def check(new, bless):
    recorded = json.loads(EXPECTED.read_text())
    failed = 0
    for r in recorded:
        got = run(new, ROOT / r["test"], r["args"])
        said = answer(r["args"], got)
        if bless:
            r["answer"] = said
        elif got["killed"] or said != r["answer"]:
            failed += 1
            print("FAIL", r["test"], *r["args"], got["killed"] or "")
            print(got["output"][-1500:])
    if bless:
        EXPECTED.write_text(json.dumps(recorded, indent=1) + "\n")
    print(f"release sweep: {len(recorded) - failed}/{len(recorded)}")
    return failed != 0


if __name__ == "__main__":
    argv = sys.argv[1:]
    if argv[:1] == ["--check"] and len(argv) > 1:
        sys.exit(check(str(Path(argv[-1]).resolve()), "--bless" in argv))
    if len(argv) not in (3, 4):
        sys.exit(__doc__)
    sweep(str(Path(argv[0]).resolve()), str(Path(argv[1]).resolve()), argv[2], int(argv[3]) if len(argv) > 3 else 2)
