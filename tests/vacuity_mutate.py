"""The mutation check of -vacuity: a part of the next-state relation it says
no step comes of, replaced by FALSE, and anything else it warns of, replaced
by TRUE, leave the verdict and the state counts.

usage: vacuity_mutate.py MANYAN SPEC.tla [...] [--strict] [--timeout S]

Each SPEC is checked with -vacuity and its .cfg, or the configuration after
its ==== line, then each reported part is replaced in a copy of its directory.
"""
import argparse
import re
import shutil
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from spec_runner import guarded, stage, workers
import tmpdirs  # noqa: E402,F401  (#1744)

PART = re.compile(r"Vacuity: (?=(No step)?)[^\n]*\n(?:[^\n]*\n)??line (\d+), col (\d+) to line (\d+), col (\d+) of module (\w+)")
KEPT = re.compile(r"^(Model checking completed.*|Error: .*|\d+ states generated, \d+ distinct.*)$", re.M)


def check(manyan, directory, spec, timeout):
    args = [manyan, "-vacuity", "-noGenerateSpecTE", "-config", spec + ".cfg", spec]
    _, output, code, killed = guarded(args, directory, timeout, 1000, (directory / (spec + ".cfg")).read_bytes())
    return output, None if killed else (code, KEPT.findall(output))


def replaced(text, by, l1, c1, l2, c2):
    """text with that span, lines and columns from 1, replaced."""
    lines = text.split("\n")
    head, tail = lines[l1 - 1][:c1 - 1], lines[l2 - 1][c2:]
    lines[l1 - 1:l2] = [head + by + tail] + [""] * (l2 - l1)
    return "\n".join(lines)


def mutate(manyan, spec, timeout):
    """The parts reported of spec that were checked and skipped, and those
    whose mutation changes the check."""
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp).resolve()
        shutil.copytree(spec.parent, directory, dirs_exist_ok=True)
        if not spec.with_suffix(".cfg").exists():
            stage(spec, directory)
        if not (directory / (spec.stem + ".cfg")).exists():
            return 0, 0, []
        output, before = check(manyan, directory, spec.stem, timeout)
        if before is None or before[0] != 0:
            return 0, 0, []
        checked, wrong = 0, []
        parts = PART.findall(output)
        for dead, *span, module in parts:
            path = directory / (module + ".tla")
            if not path.exists():
                continue
            text = path.read_text()
            path.write_text(replaced(text, "FALSE" if dead else "TRUE", *map(int, span)))
            _, after = check(manyan, directory, spec.stem, timeout)
            path.write_text(text)
            checked += after is not None
            if after is not None and after != before:
                wrong.append(f"{module} {':'.join(span)}: {before} became {after}")
        return checked, len(parts) - checked, wrong


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("engine")
    parser.add_argument("specs", nargs="+")
    parser.add_argument("--strict", action="store_true")
    parser.add_argument("--timeout", type=int, default=60)
    args = parser.parse_args()
    manyan = str(Path(args.engine).resolve())
    specs = [Path(s).resolve() for s in args.specs]
    parts, skipped, failed = 0, 0, 0
    with ThreadPoolExecutor(max_workers=workers(1000)) as pool:
        for spec, (n, unchecked, wrong) in zip(specs, pool.map(lambda s: mutate(manyan, s, args.timeout), specs)):
            parts += n
            skipped += unchecked
            failed += len(wrong)
            for w in wrong:
                print("FAIL", spec, w)
    print(f"{'vacuity mutation':24} {parts - failed:4}/{parts}, {skipped} not checked")
    return 1 if args.strict and (failed or skipped or not parts) else 0


if __name__ == "__main__":
    sys.exit(main())
