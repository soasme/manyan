"""Check each design spec in specs/ with an engine, and with TLC when given.

usage: check.py ENGINE [--tlc "TLC CMD"] [--specs DIR]

specs/FEATURE/Module.tla is a spec, with a config Module.cfg, and more as
Module_NAME.cfg. The engine must check each config without error, unless the
config has a line `\\* expect: NAME violated` (a hunt: a defect the spec must
still see, so that its invariant is not vacuous). With --tlc,
TLC checks the same config and must print the same report, state counts
included; for a hunt, the same violation and counts, not the same trace. Exit 1 on any violation or disagreement, and when no config was
checked though a spec exists (a glob or path that no longer finds them).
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


def configs(root):
    """Each config with its module: the longest name the config's starts with."""
    for directory in sorted(p for p in root.iterdir() if p.is_dir()):
        modules = sorted(directory.glob("*.tla"), key=lambda m: -len(m.stem))
        for cfg in sorted(directory.glob("*.cfg")):
            for tla in modules:
                if cfg.stem == tla.stem or cfg.stem.startswith(tla.stem + "_"):
                    yield tla, cfg
                    break


def run(command, tla, cfg):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for file in tla.parent.iterdir():
            if file.is_file():
                shutil.copy(file, directory)
        done = subprocess.run(command + ["-config", cfg.name, tla.stem], cwd=directory,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        return spec_runner.normalize(done.stdout, directory) + f"exit {done.returncode}\n"


def verdict(report):
    """What a hunt's engines must agree on: the violation and the counts, not the trace,
    which a liveness check may pick differently. A liveness violation has no counts to
    agree on: TLC checks liveness on the part of the graph it has made at that moment,
    so how far it had got when it found the violation depends on the machine's speed."""
    lines = [line for line in report.splitlines()
             if re.match(r"Error: (Invariant|Temporal|Action)|\d+ states generated|The depth|exit ", line)]
    if any(line.startswith("Error: Temporal") for line in lines):
        lines = [line for line in lines if not re.match(r"\d+ states generated|The depth", line)]
    return lines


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
    if tlc:
        theirs = run(spec_runner.oracle_command(tlc), tla, cfg)
        if (verdict(theirs) != verdict(mine)) if found else (theirs != mine):
            return False, mine + "TLC prints a different report:\n" + "\n".join(verdict(theirs)) + "\n"
    return True, mine


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("engine")
    parser.add_argument("--tlc")
    parser.add_argument("--specs", type=Path, default=Path(__file__).parent)
    args = parser.parse_args()
    engine = [str(Path(args.engine).resolve())]
    todo = list(configs(args.specs))
    failed = 0
    with ThreadPoolExecutor(spec_runner.workers(1000, 2)) as pool:
        for (tla, cfg), (ok, mine) in zip(todo, pool.map(lambda c: check(engine, args.tlc, *c), todo)):
            failed += not ok
            print("ok  " if ok else "FAIL", cfg.relative_to(ROOT))
            if not ok:
                print(mine)
    print(f"{len(todo) - failed}/{len(todo)} configs checked")
    empty = not todo and any(args.specs.glob("*/*.tla"))
    if empty:
        print("no config found for the specs in", args.specs)
    return 1 if failed or empty else 0


if __name__ == "__main__":
    sys.exit(main())
