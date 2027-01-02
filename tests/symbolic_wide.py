"""Check -symbolic against the explicit engine on the models of tests/symbolic/wide_*.tla, whose integers pass 64 bits.

usage: symbolic_wide.py MANYAN

-symbolic holds integers in 64 bits. On each model it must give the verdict
of -strict, where the explicit engine's integers are TLA+'s, or refuse the
model with a message naming a number of more than 64 bits; the verdict
of no other. Where it refuses, the explicit engine without -strict, whose
numerals and results stay in TLC's, refuses too.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from spec_runner import ROOT, stage

TESTS = ROOT / "tests/symbolic"


def outcome(output, code):
    """The verdict of a run: no error, the invariant violated, or an error."""
    violated = re.search(r"^Error: Invariant (\S+) is violated", output, flags=re.M)
    if code == 0:
        return "ok"
    return f"violated {violated.group(1)}" if violated else "error"


def run(manyan, path, *options):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        stage(path, directory)
        length = re.search(r"^\\\* options: -length (\d+)", path.read_text(), flags=re.M).group(1)
        symbolic = ["-symbolic", "-length", length] if "-symbolic" in options else ["-deadlock"]
        args = [manyan, *[o for o in options if o != "-symbolic"], *symbolic, "-config", path.stem + ".cfg", path.stem]
        done = subprocess.run(args, cwd=directory, capture_output=True, text=True, timeout=600)
        return outcome(done.stdout, done.returncode), done.stdout


def main():
    manyan = str(Path(sys.argv[1]).resolve())
    failed = 0
    tests = sorted(TESTS.glob("wide_*.tla"))
    for path in tests:
        explicit, _ = run(manyan, path)
        exact, _ = run(manyan, path, "-strict")
        symbolic, output = run(manyan, path, "-symbolic")
        notes = []
        if symbolic == "error":
            if not re.search(r"\d{19,}", output):
                notes.append("the refusal names no number of more than 64 bits")
            if explicit == "ok":
                notes.append("the explicit engine gives a verdict where -symbolic refuses")
        elif symbolic != exact:
            notes.append(f"-symbolic says {symbolic}, and -strict says {exact}")
        if notes:
            failed += 1
            print("FAIL", path.relative_to(ROOT), "-", "; ".join(notes))
    print(f"{'symbolic wide':24} {len(tests) - failed:4}/{len(tests)}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
