#!/usr/bin/env python3
"""Exit statuses against TLC's, over tests/verdicts_cases.py: no silent pass.

tests/verdicts.json holds the status TLC a121004 gave each case, so no Java is
needed. A case where Manyan differs on purpose is in KNOWN, with its reason.

usage: verdicts.py MANYAN [--only TEXT] [-j N]
       verdicts.py MANYAN --record --oracle "java -cp ... tlc2.TLC"
"""
import argparse, hashlib, json, os, pathlib, shlex, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

from verdicts_cases import CASES, random_case
import tmpdirs  # noqa: E402,F401  (#1744)

EXPECTED = pathlib.Path(__file__).resolve().parent / "verdicts.json"
SEEDS = range(1000)
KNOWN = {   # name: (Manyan's status, reason)
    "spec-box-disj-x=3)": (255, "#1370: the fix takes TLC's answer"),
}


def specifications():
    yield from CASES.items()
    for seed in SEEDS:
        yield f"random-{seed}", random_case(seed)


def digest(cases):
    return hashlib.sha256(json.dumps(cases, sort_keys=True).encode()).hexdigest()


def status(command, files):
    with tempfile.TemporaryDirectory(prefix="verdicts-") as d:
        for name, text in files.items():
            pathlib.Path(d, name).write_text(text, encoding="utf-8")
        try:
            return subprocess.run(command + ["-workers", "1", "M"], cwd=d, capture_output=True, timeout=120).returncode
        except subprocess.TimeoutExpired:
            return "timeout"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("manyan")
    ap.add_argument("--only", help="the cases whose name has this text")
    ap.add_argument("-j", "--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--record", action="store_true", help="rewrite the expected statuses from --oracle")
    ap.add_argument("--oracle", help="TLC's command line")
    args = ap.parse_args()
    if args.record and (not args.oracle or args.only):
        ap.error("--record needs --oracle, and every case")
    cases = dict(specifications())
    if args.record:
        command = shlex.split(args.oracle) + ["-noGenerateSpecTE", "-metadir", "md"]
    else:
        command = [os.path.abspath(args.manyan)]
        expected = json.loads(EXPECTED.read_text())
        if expected["cases"] != digest(cases):
            sys.exit(f"the cases are not those of {EXPECTED.name}: --record them again")
    names = [n for n in cases if not args.only or args.only in n]
    with ThreadPoolExecutor(args.jobs) as pool:
        got = dict(zip(names, pool.map(lambda n: status(command, cases[n]), names)))
    if args.record:
        lines = ",\n".join(f"  {json.dumps(n)}: {json.dumps(s)}" for n, s in got.items())
        EXPECTED.write_text(f'{{"cases": "{digest(cases)}",\n "status": {{\n{lines}\n}}}}\n')
        return 0
    failed = silent = 0
    for n in names:
        want = expected["status"][n]
        if got[n] != want and got[n] != KNOWN.get(n, (None,))[0]:
            failed += 1
            silent += got[n] == 0
            print(f"FAIL {n}: exit {got[n]}, TLC {want}")
    print(f"verdicts: {len(names)} specifications, {failed} differ from TLC, {silent} of them silent passes")
    return 1 if failed or not names else 0


if __name__ == "__main__":
    sys.exit(main())
