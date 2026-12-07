"""ref on the values tests/spec prints: each `ASSUME PrintT(e)` of a test
whose assumptions are all of that form, one line each, and whose output
starts with as many lines, one for each. ref is asked whether e is the
value printed. Those it answers `differs` for are listed in DIFFERS with
why; any other fails. The rest are counted by what ref answers (an
expression that uses the module's definitions is `unknown` to ref, which
reads expressions alone); with -v, each with its answer."""
import collections, re, subprocess, sys
from pathlib import Path

import spec_runner

# Expressions whose value ref and the test disagree on, and why.
DIFFERS = {
}

PRINT = re.compile(r"^ASSUME\s+(?:\w+\s*==\s*)?PrintT\((.*)\)\s*$")
WARNING = re.compile(r"^line \d+, col \d+ to line")
TLC = re.compile(r"^(Finished computing|Error:|Warning:|Model checking|exit \d+|The |\d+ states generated)")


def cases(path):
    """The (expression, value printed) pairs of a test, or none."""
    if spec_runner.options(path) or not path.with_suffix(".out").exists():
        return []
    module = re.split(r"^====+[ \t]*$", path.read_text(errors="replace"), flags=re.M)[0]
    assumes = [l for l in module.split("\n") if re.match(r"^\s*ASSUME\b", l)]
    exprs = [m.group(1) for l in assumes if (m := PRINT.match(l))]
    if not exprs or len(exprs) != len(assumes) or module.count("Print") != len(exprs):
        return []
    out = path.with_suffix(".out").read_text(errors="replace").split("\n")
    while out and WARNING.match(out[0]):  # a SANY warning: where, a blank line, what, a blank line
        out = out[out.index("", 2) + 1:]
    printed = out[:next(i for i, l in enumerate(out) if TLC.match(l))]
    return list(zip(exprs, printed)) if len(printed) == len(exprs) else []


ref = Path(sys.argv[1]).resolve()
counts, failed = collections.Counter(), []
for path in sorted(spec_runner.SPEC.rglob("*.tla")):
    pairs = cases(path)
    if not pairs:
        continue
    lines = "".join(f"{e}\t{v}\n" for e, v in pairs)
    got = subprocess.run([str(ref)], input=lines, capture_output=True, text=True, timeout=60).stdout.split("\n")
    for (e, v), answer in zip(pairs, got):
        key = f"{path.relative_to(spec_runner.SPEC).with_suffix('')}: {e}"
        kind = answer.split(":")[0]
        if "-v" in sys.argv and kind != "same":
            print(key[:100], "|", answer[:100])
        counts[kind] += 1
        if kind == "differs" and key not in DIFFERS:
            failed.append(f"{key}  printed {v}, ref {answer}")
        elif kind != "differs" and key in DIFFERS:
            print(f"{key}: {kind} now; take it out of DIFFERS")
print(", ".join(f"{n} {k}" for k, n in counts.most_common()), "of the values tests/spec prints")
for f in failed:
    print("WRONG", f)
sys.exit(1 if failed else 0)
