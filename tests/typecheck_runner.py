"""Run the type checking tests (tests/typecheck) on Manyan, with Apalache as the oracle.

usage: typecheck_runner.py MANYAN [--oracle JAVA] [--bless] [--only SUBSTRING] [--strict]

A test is NAME.tla, a module, with the modules it uses in NAME.files.
NAME.out is the outcome `apalache-mc typecheck` gives: Type checker [OK],
with the definitions whose annotations it warns are too general, or
Type checker [FAILED] with the definitions whose types it could not
compute and where each is, or its typing input error; then the exit status. Manyan's
`-typecheck` prints the same lines; the messages that explain a type
error are not compared. The rows of the type annotation standard's table
of operators are tests too (types_standard.py).

NAME.out is Manyan's: --bless writes it. With --oracle, Apalache must
give NAME.out too, but for a test with a line `\\* semantics: WHY`, where
Apalache's outcome is wrong and must differ. JAVA is the java command
with Apalache's jar on its class path: one JVM (ApalacheLoop.java) checks
every test. Each run of Manyan is killed past --memory MB resident (500),
and only as many run at once as keep to half the machine's memory.
"""
import argparse
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import types_standard
from spec_runner import DISK_FLOOR, ROOT, cross_check, guarded, stage, workers
import tmpdirs  # noqa: E402,F401  (#1744)

TESTS = ROOT / "tests/typecheck"


def outcome(output, code):
    output = re.sub(r"\s+[IEW]@[\d:.]+$", "", output, flags=re.M)
    error = re.search(r"^Typing input error: .*$", output, flags=re.M)
    if error:
        return f"{error.group(0)}\nexit {code}\n"
    if re.search(r"^Type checker \[OK\]$", output, flags=re.M):
        general = re.findall(r": (\S+)'s type annotation .* is too general, inferred: ", output)
        return "".join(["Type checker [OK]\n", *(f"too general: {name}\n" for name in sorted(general)), f"exit {code}\n"])
    failed = re.findall(r"^\[(\S+)\]: Error when computing the type of (\S+)$", output, flags=re.M)
    if re.search(r"^Type checker \[FAILED\]$", output, flags=re.M):
        return f"Type checker [FAILED] {' '.join(f'{name} at {where}' for where, name in failed)}\nexit {code}\n"
    if "Error: Parsing or semantic analysis failed." in output:
        return f"Error: Parsing or semantic analysis failed.\nexit {code}\n"
    return f"Failure {output.strip()[-200:]}\nexit {code}\n"


class Apalache:
    """Apalache's typecheck on one module after another, in one JVM, started again if it dies."""

    def __init__(self, java, directory):
        self.command = java[:1] + ["-Xmx1500m", f"-Djava.io.tmpdir={directory}"] + java[1:] + [str(ROOT / "tests/ApalacheLoop.java")]
        self.directory = directory
        self.process = None

    def typecheck(self, path):
        if shutil.disk_usage(self.directory).free < DISK_FLOOR:
            return f"under {DISK_FLOOR >> 30} GB of disk left", "killed"
        if not self.process or self.process.poll() is not None:
            self.process = subprocess.Popen(self.command, cwd=self.directory, stdin=subprocess.PIPE,
                                            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
        timer = threading.Timer(300, self.process.kill)
        timer.start()
        self.process.stdin.write(f"{path}\n")
        self.process.stdin.flush()
        lines = []
        for line in self.process.stdout:
            if line.startswith("EXIT "):
                break
            lines.append(line)
        else:
            self.process.wait()
            line = "EXIT -1"
        timer.cancel()
        # its files: SANY's copies of the standard modules, and the run's directory
        for made in [*self.directory.glob("sanyimp*"), *self.directory.glob("tlc-*"), path.parent / "out"]:
            shutil.rmtree(made, ignore_errors=True)
        return "".join(lines), int(line.split()[1])

    def outcome(self, path):
        """As outcome, without the number Apalache gives an assumption."""
        return re.sub(r"(?<= )ASSUME\d+(?= at )", "ASSUME", outcome(*self.typecheck(path)))

    def close(self):
        if self.process:
            self.process.kill()
            self.process.wait()


def unnamed(text):
    """An input error without the definition's name, for which Apalache may have `some declaration`."""
    return re.sub(r"(annotation of|alias of|in front of) (some declaration|[^\s:]+)", r"\1 _", text)


def run(engine, path, directory, memory):
    _, output, code, killed = guarded(engine + ["-typecheck", path.stem], directory, 300, memory, b"")
    return (f"{killed}\n" if killed else outcome(output, code)), output


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("engine")
    parser.add_argument("--oracle")
    parser.add_argument("--bless", action="store_true")
    parser.add_argument("--only", default="")
    parser.add_argument("--strict", action="store_true")
    parser.add_argument("--verbose", action="store_true")
    parser.add_argument("--memory", type=int, default=500)
    args = parser.parse_args()
    engine = shlex.split(args.engine)
    if "/" in engine[0]:
        engine[0] = str(Path(engine[0]).resolve())
    tests = sorted(p for p in TESTS.rglob("*.tla") if ".files" not in p.parent.name and args.only in str(p.relative_to(TESTS)))
    rows = [test for test in types_standard.table_tests() if args.only in test[1]]
    scratch = tempfile.TemporaryDirectory()
    apalache = Apalache(shlex.split(args.oracle), Path(scratch.name).resolve()) if args.oracle else None
    turn = threading.Lock()

    def check(path):
        expected_path = path.with_suffix(".out")
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp).resolve()
            stage(path, directory)
            actual, output = run(engine, path, directory, args.memory)
            if args.bless:
                expected_path.write_text(actual)
            if not expected_path.exists():
                return path.relative_to(ROOT), ["no " + expected_path.name], ""
            expected = expected_path.read_text()
            notes = [] if actual == expected else ["outcome differs: " + actual.replace("\n", " ")]
            if apalache:
                with turn:
                    reference = apalache.outcome(directory / path.name)
                if "some declaration" in reference:
                    reference, expected = unnamed(reference), unnamed(expected)
                notes += cross_check(reference, expected, path)
        return path.relative_to(ROOT), notes, output

    def check_row(test):
        """A row's type is its expression's, and a type with a part of it changed is not."""
        row, name, text, stubs, well_typed = test
        want = "Type checker [OK]\nexit 0\n" if well_typed else "Type checker [FAILED] Op at "
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp).resolve()
            for module, body in [(name, text), *stubs]:
                (directory / f"{module}.tla").write_text(body)
            path = directory / f"{name}.tla"
            actual, output = run(engine, path, directory, args.memory)
            notes = [] if actual.startswith(want) else ["not as the table: " + actual.replace("\n", " ")]
            if apalache:
                with turn:
                    reference = apalache.outcome(path)
                if reference.startswith(want) == (row in types_standard.APALACHE_FAILS):
                    notes.append("Apalache not as expected: " + reference.replace("\n", " "))
        return f"types.md {name}", notes, output

    failed = {}
    with ThreadPoolExecutor(max_workers=workers(args.memory)) as pool:
        for suite, results in ("typecheck", pool.map(check, tests)), ("types.md's table", pool.map(check_row, rows)):
            failed[suite] = 0
            for name, notes, output in results:
                if notes:
                    failed[suite] += 1
                    print("FAIL", name, "-", "; ".join(notes))
                    if args.verbose:
                        print(output)
    if apalache:
        apalache.close()
    for suite, total in ("typecheck", len(tests)), ("types.md's table", len(rows)):
        print(f"{suite:24} {total - failed[suite]:4}/{total}")
    return 1 if any(failed.values()) and args.strict else 0


if __name__ == "__main__":
    sys.exit(main())
