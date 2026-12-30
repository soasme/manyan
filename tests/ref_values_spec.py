"""ref on the values tests/spec prints: each `ASSUME PrintT(e)` of a test
whose assumptions are all of that form, one line each, and whose output
starts with as many lines, one for each. ref is asked whether e is the
value printed: alone, and where it cannot tell, in the test's module,
that assumption made `ASSUME (e) = (value)` and the others `ASSUME TRUE`
(`assumptions hold` is the same, `assume FALSE` differs). Those it
answers `differs` for are listed in DIFFERS with why; any other fails.
The rest are counted by what ref answers; with -v, each with its answer."""
import collections, re, subprocess, sys, tempfile
from pathlib import Path

import spec_runner
import tmpdirs  # noqa: E402,F401  (#1744)

# Expressions whose value ref and the test disagree on, and why.
DIFFERS = {
    "parsing/land_after_list: A": "manyan-sem reads \\land in a bullet list's column as a bullet; SANY reads it as infix over the list (#1257)",
    "config/cfg_override_instance: <<Lim, Twice, K, TwiceK>>": "manyan-sem applies a cfg value of an instanced name inside the instanced module; TLC (whose cfg language this is) changes only the root's references (#1272)",
}

PRINT = re.compile(r"^ASSUME\s+(?:\w+\s*==\s*)?PrintT\((.*)\)\s*$")
WARNING = re.compile(r"^line \d+, col \d+ to line")
TLC = re.compile(r"^(Finished computing|Error:|Warning:|Model checking|exit \d+|The |\d+ states generated)")


def cases(path):
    """The (expression, value printed) pairs of a test, or none."""
    # -strict asks for the values ref gives
    if spec_runner.options(path) not in ([], ["-strict"]) or not path.with_suffix(".out").exists():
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


def in_module(path, i, e, v):
    """ref's answer for the i-th PrintT(e) of the test, printed v, in its module."""
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        spec_runner.stage(path, d)
        lines, n = (d / path.name).read_text(errors="replace").split("\n"), 0
        for k, l in enumerate(lines):
            if PRINT.match(l):
                lines[k] = f"ASSUME ({e}) = ({v})" if n == i else "ASSUME TRUE"
                n += 1
        (d / path.name).write_text("\n".join(lines))
        _, text, _, killed = spec_runner.guarded([str(ref), "model", path.name, path.stem + ".cfg"], d, 10, 1000)
    out = (killed or text).strip().split("\n")
    if out[0] == "assume FALSE":
        return "differs: in the module"
    # the assumptions checked, ref goes on to the behaviors the configuration names
    return "same" if out[0] == "assumptions hold" or out[0].startswith("states ") else out[-1]


ref = Path(sys.argv[1]).resolve()
counts, failed = collections.Counter(), []
for path in sorted(spec_runner.SPEC.rglob("*.tla")):
    if path.stem.endswith("_tlc"):   # what TLC does where -strict (and ref) follow the book
        continue
    pairs = cases(path)
    if not pairs:
        continue
    lines = "".join(f"{e}\t{v}\n" for e, v in pairs)
    got = subprocess.run([str(ref)], input=lines, capture_output=True, text=True, timeout=60).stdout.split("\n")
    for i, ((e, v), answer) in enumerate(zip(pairs, got)):
        if answer.startswith("unknown"):
            answer = in_module(path, i, e, v)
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
