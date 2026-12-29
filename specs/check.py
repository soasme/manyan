"""Check each design spec in specs/ with an engine, and with TLC when given.

usage: check.py ENGINE [--tlc "TLC CMD"]

specs/FEATURE/Module.tla is a spec, with a config Module.cfg, and more as
Module_NAME.cfg. The engine must check each config without error, unless the
config has a line `\\* expect: NAME violated` (a hunt: a defect the spec must
still see, so that its invariant is not vacuous). With --tlc,
TLC checks the same config and must print the same report, state counts
included. Exit 1 on any violation or disagreement.
"""
import argparse
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests"))
import spec_runner  # noqa: E402


def configs():
    for tla in sorted(Path(__file__).parent.glob("*/*.tla")):
        for cfg in sorted(tla.parent.glob(tla.stem + "[._]*cfg")):
            yield tla, cfg


def run(command, tla, cfg):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for file in tla.parent.iterdir():
            if file.is_file():
                shutil.copy(file, directory)
        done = subprocess.run(command + ["-config", cfg.name, tla.stem], cwd=directory,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        return spec_runner.normalize(done.stdout, directory) + f"exit {done.returncode}\n"


def check(engine, tlc, tla, cfg):
    mine = run(engine, tla, cfg)
    found = re.search(r"^\\\* expect: (\w+) violated$", cfg.read_text(), flags=re.M)
    if found:
        wanted = rf"^Error: (Invariant|Temporal property|Action property) {found.group(1)} (is|was) violated"
        ok = re.search(wanted, mine, re.M)
    else:
        ok = "No error has been found" in mine
    if not ok:
        return False, mine
    if tlc and run(spec_runner.oracle_command(tlc), tla, cfg) != mine:
        return False, mine + "TLC prints a different report\n"
    return True, mine


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("engine")
    parser.add_argument("--tlc")
    args = parser.parse_args()
    engine = [str(Path(args.engine).resolve())]
    todo = list(configs())
    failed = 0
    with ThreadPoolExecutor(spec_runner.workers(1000, 2)) as pool:
        for (tla, cfg), (ok, mine) in zip(todo, pool.map(lambda c: check(engine, args.tlc, *c), todo)):
            failed += not ok
            print("ok  " if ok else "FAIL", cfg.relative_to(ROOT))
            if not ok:
                print(mine)
    print(f"{len(todo) - failed}/{len(todo)} configs checked")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
