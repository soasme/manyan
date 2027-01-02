"""ref model on every model tests/spec checks: the verdict the test expects
should be the one TLA+'s meaning gives.

Of a test's expected output: with no error, its distinct states and the
depth of the search; with an invariant violated or a deadlock, that ref
finds it at the length of the trace, and nothing before (where the
levels never end, ref searches as far as the first error: `cut`); with a temporal
property violated, that ref finds one violated; with an assumption false,
that ref finds one false; and where the configuration names no behavior,
so TLC checks the assumptions alone, that they hold. A test whose options
change what is checked (-simulate, -depth, -view, ...) is left out.
Where ref cannot answer (undefined, unknown, an error, a timeout), or
leaves open a property the expected verdict rests on, the test is
counted, not failed; with -v, each with why. Those ref and the test
disagree on are listed in DIFFERS with why; any other fails. Arguments
after ref keep only the tests whose paths hold one of them."""
import collections, pathlib, re, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

import spec_runner
import tmpdirs  # noqa: E402,F401  (#1744)

# Tests whose verdict ref disagrees with, and why.
DIFFERS = {
    # A known gap of manyan-sem, soasme/manyan#550, whose fix removes this entry. It splits the
    # SPECIFICATION after folding this FALSE conjunct, so the whole Spec reads as Init == FALSE:
    # 0 states. TLC splits at /\ first, as Manyan, so the 3 states are right. The verdicts agree.
    "liveness/spec_conjunct_tautology": "manyan-sem splits the SPECIFICATION after folding its FALSE conjunct (#550): no state",
    "checking/constraint_initial": "TLC counts the level of initial states the constraint drops: depth 1 of none",
    "errors/alias_format_width_continue": "TLC runs out of memory printing the behavior to the violation, and prints its initial state alone",
    "book/instance_enabled_kept": "§17.8: main's manyan-sem lacks #894; #894 removes this",
    "config/module_override_constraint": "manyan-sem applies a [M] cfg override to the definition the cfg names; TLC (whose cfg language this is) applies it only to references in the spec (#1238)",
    "config/module_override_invariant": "manyan-sem applies a [M] cfg override to the definition the cfg names; TLC (whose cfg language this is) applies it only to references in the spec (#1238)",
    "modules/monolith_apalache": "manyan-sem has no text of Apalache, which Manyan builds in, so the spec's own Apalache module in its file is the one it reads (lean/README.md)",
    "config/cfg_replace_instance": "manyan-sem applies an unscoped cfg replacement inside an instanced module; TLC (whose cfg language this is) changes only the root's references (#1272)",
}

# Options that leave the verdict as it is; a test with any other is left out. With
# -messagesAsErrors a warning stops TLC before any verdict. (-tool drops the Error: that
# marks a violation, so its tests would read as runs that found none.) -strict asks for the
# answers ref gives, so its expected output is ref's to agree with.
NEUTRAL = {"-strict", "-workers", "-fp", "-seed", "-dumpTrace", "-dump", "-difftrace", "-coverage", "-terse", "-nowarning",
           "-metadir", "-lncheck", "-deadlock", "-continue", "-checkpoint", "-gzip", "-noTE", "-noGenerateSpecTE", "-cleanup",
           "-messagesAsErrors"}


def expected(text, opts):
    """What the test's output says of the model: a dict, or None if it is no verdict."""
    numbers = [int(n) for n in re.findall(r"^State (\d+):", text, re.M)]
    trace = next((i for i, n in enumerate(numbers) if n != i + 1), len(numbers))   # the first trace's
    if m := re.search(r"^Error: Invariant (\S+) is violated( by the initial state)?", text, re.M):
        return {"invariant": (m.group(1), 1 if m.group(2) else trace)} if trace or m.group(2) else None
    if re.search(r"^Error: Deadlock reached\.", text, re.M):
        return {"deadlock": trace} if trace else None
    if m := re.search(r"^Error: Temporal (?:property (\S+) was violated\.|properties were violated(?:\.|: (\S+)\.))", text, re.M):
        return {"property": m.group(1) or m.group(2)}   # the name, or None: some property
    if re.search(r"^Error: Assumption .* is false\.", text, re.M):
        return {"assume": False}
    if re.search(r"^Error:", text, re.M) or "-continue" in opts:
        return None
    states = re.search(r"^\d+ states generated, (\d+) distinct states found, 0 states left on queue\.", text, re.M)
    depth = re.search(r"^The depth of the complete state graph search is (\d+)\.", text, re.M)
    if not states or not depth:
        return None
    return {"states": int(states.group(1)), "depth": int(depth.group(1))}


def verdict(lines):
    """ref model's answer: a dict, or why it gives none."""
    if lines in (["assume FALSE"], ["assumptions hold"]):
        return {"assume": lines == ["assumptions hold"]}
    got = {"invariants": {}, "properties": {}}
    for line in lines:
        w = line.split()
        if not w:
            continue
        if w[0] in ("states", "init", "depth", "deadlock", "cut") and len(w) == 2 and w[1].isdigit():
            got[w[0]] = int(w[1])
        elif w[0] == "invariant" and len(w) == 3:
            got["invariants"][w[1]] = int(w[2])
        elif w[0] == "property" and len(w) == 3 and w[2] in ("holds", "violated"):
            got["properties"][w[1]] = w[2]
        elif w[0] == "property" and len(w) > 3 and w[2] in ("undefined:", "unknown:"):
            got["properties"][w[1]] = line   # open: why
        else:
            return line.split(":")[0]
    return got


def errors(got, opts):
    """The invariants ref finds violated, and a deadlock where TLC checks for one: name to depth."""
    bad = dict(got["invariants"])
    if "-deadlock" not in opts and "deadlock" in got:
        bad["deadlock"] = got["deadlock"]
    return bad


def compare(want, got, opts):
    """Why the verdicts disagree, or None."""
    if "assume" in got:   # an assumption false, or the assumptions all TLC checks
        if want == ({"states": 0, "depth": 0} if got["assume"] else {"assume": False}):
            return None
        return f"assumptions {'hold' if got['assume'] else 'false'}, the test {want}"
    if "assume" in want:
        return "the assumptions hold, the test's are false"
    if "states" in want:
        if (got.get("states"), got.get("depth")) != (want["states"], want["depth"]):
            return f"states {got.get('states')} depth {got.get('depth')}, the test {want['states']} and {want['depth']}"
        if found := errors(got, opts) or {x: v for x, v in got["properties"].items() if v == "violated"}:
            return f"{found}, the test finds no error"
        return None
    bad = errors(got, opts)
    if "cut" in got and "invariant" not in want and "deadlock" not in want:
        return f"in the first {got['cut']} levels {bad}, the test {want}"
    if "property" in want:
        said = got["properties"].get(want["property"])
        ok = said == "violated" if said else "violated" in got["properties"].values()
        return None if ok else f"{want['property']} not violated: {got['properties']}"
    name, at = want["invariant"] if "invariant" in want else ("deadlock", want["deadlock"])
    if name not in bad and "violated" in got["properties"].values():   # TLC checks []P as an invariant, named P
        return None
    if bad.get(name) != at:
        return f"{name} at {bad.get(name)}, the test's trace {at}"
    if earlier := {k: v for k, v in bad.items() if v < at}:
        return f"{earlier} before {name} at {at}"
    return None


def one(path):
    opts = spec_runner.options(path)
    config = path.read_text(errors="replace").split("\n====")[-1]
    if (any(o.startswith("-") and o not in NEUTRAL for o in opts) or path.with_suffix(".in").exists()
            or re.search(r"^\s*(SYMMETRY|VIEW)\b", config, re.M)):
        return path, "left out", None
    out = path.with_suffix(".out")
    want = expected(out.read_text(errors="replace"), opts) if out.exists() else None
    if want is None:
        return path, "no verdict", None
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)
        spec_runner.stage(path, d)
        _, text, _, killed = spec_runner.guarded([str(ref), "model", path.name, path.stem + ".cfg"], d, 10, 1000)
    if killed:
        if "-v" in sys.argv:
            print(path.relative_to(spec_runner.SPEC), "|", killed, flush=True)
        return path, killed.split()[0] + " " + killed.split()[-1], None
    got = verdict(text.strip().split("\n"))
    if isinstance(got, str):
        if "-v" in sys.argv:
            print(path.relative_to(spec_runner.SPEC), "|", text.strip().split("\n")[-1][:200], flush=True)
        return path, got, None
    if "cut" in got and not errors(got, opts):
        return path, "cut short", None   # its errors, a deadlock TLC does not check for
    props = got.get("properties", {}).values()
    opens = [p for p in props if p not in ("holds", "violated")]
    if opens and ("states" in want or "property" in want and
                  got["properties"].get(want["property"]) != "violated" and (want["property"] or "violated" not in props)):
        if "-v" in sys.argv:   # the verdict the test expects rests on a property ref leaves open
            print(path.relative_to(spec_runner.SPEC), "|", opens[0][:200], flush=True)
        return path, opens[0].split()[2].rstrip(":"), None
    return path, "agrees", compare(want, got, opts)


def main():
    global ref
    ref, only = pathlib.Path(sys.argv[1]).resolve(), [a for a in sys.argv[2:] if a != "-v"]   # only: the tests whose names hold one of these
    # NAME_tlc pins what TLC does where -strict (and ref) follow the book
    tests = [p for p in sorted(spec_runner.SPEC.rglob("*.tla")) if not p.stem.endswith("_tlc") and (not only or any(o in str(p) for o in only))]
    counts, failed = collections.Counter(), []
    with ThreadPoolExecutor(2) as pool:
        for path, how, why in pool.map(one, tests):
            key = str(path.relative_to(spec_runner.SPEC).with_suffix(""))
            if why and key not in DIFFERS:
                failed.append(f"{key}: {why}")
            elif not why and key in DIFFERS:
                print(f"{key}: agrees now; take it out of DIFFERS")
            counts["differs" if why else how] += 1
    print(", ".join(f"{n} {k}" for k, n in counts.most_common()), "of the models tests/spec checks")
    for f in failed:
        print("WRONG", f)
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
