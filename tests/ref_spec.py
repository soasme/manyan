"""ref trace on every trace TLC prints in tests/spec: the module, its
configuration (after the last ==== line), its .files, and TLC's output.

A trace TLC prints should be a behavior of its specification. Those that
are not are listed below with why; any other is a bug in ref or in TLC,
and fails. The rest are counted by what ref answers."""
import collections, pathlib, re, shutil, subprocess, sys, tempfile
import tmpdirs  # noqa: E402,F401  (#1744)

# Traces ref says are not behaviors, and why.
NOT_BEHAVIORS = {
    "checking/dump_states": "-dump states lists the states found, not a trace",
    "liveness/dump_stuttering": "-dump states lists the states found, not a trace",
    "checking/view_tuple_names": "-view prints the view's tuple, not the state",
    "checking/view_trace_rebuilt": "under a VIEW TLC rebuilds the trace from fingerprints: hidden goes 2 to 4",
}

ref = pathlib.Path(sys.argv[1]).resolve()
spec = pathlib.Path(__file__).parent / "spec"
counts = collections.Counter()
failed = []
for out in sorted(spec.rglob("*.out")):
    text = out.read_text(errors="replace")
    tla = out.with_suffix(".tla")
    # NAME_tlc pins what TLC does where -strict (and ref) follow the book
    if not re.search(r"^State 1:", text, re.M) or not tla.exists() or tla.stem.endswith("_tlc"):
        continue
    lines = tla.read_text(errors="replace").split("\n")
    ends = [i for i, l in enumerate(lines) if re.match(r"^\s*={4,}", l)]
    name = re.search(r"MODULE\s+(\w+)", "\n".join(lines))
    if not ends or not name:
        continue
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)
        files = tla.with_suffix(".files")
        if files.is_dir():
            for f in files.iterdir():
                if f.is_file():
                    shutil.copy(f, d / f.name)
        m = name.group(1)
        (d / f"{m}.tla").write_text("\n".join(lines[: ends[-1] + 1]) + "\n")
        # the configuration after the module, or one inside the file, as a TTrace spec has it
        config = re.search(r"^-{4,}\s*CONFIG\s+\w+\s*-{4,}\s*$(.*?)^={4,}", "\n".join(lines), re.M | re.S)
        (d / f"{m}.cfg").write_text(config.group(1) if config else "\n".join(lines[ends[-1] + 1 :]))
        (d / "trace.out").write_text(text)
        try:
            r = subprocess.run([str(ref), "trace", f"{m}.tla", f"{m}.cfg", "trace.out"], cwd=d,
                               capture_output=True, text=True, timeout=20)
            got = (r.stdout.strip() or r.stderr.strip()).split("\n")
        except subprocess.TimeoutExpired:
            got = ["timeout"]
    key = str(out.relative_to(spec).with_suffix(""))
    if len(got) > 1 and got[1].startswith("not a behavior"):
        counts["not a behavior"] += 1
        if key not in NOT_BEHAVIORS:
            failed.append(f"{key}: {' | '.join(got)}")
    elif len(got) > 1 and got[1] == "behavior":
        counts["behavior"] += 1
        if key in NOT_BEHAVIORS:
            print(f"{key}: a behavior now; take it out of NOT_BEHAVIORS")
    else:
        # an answer about the whole trace, or about its steps (`behavior undefined: ...`)
        why = got[1].removeprefix("behavior ") if len(got) > 1 else got[0]
        counts[why.split(":")[0]] += 1
        if "-v" in sys.argv:
            print(f"{key} | {why}")
        if "does not extend" in why:
            failed.append(f"{key}: {why}")
print(", ".join(f"{n} {k}" for k, n in counts.most_common()), f"of {sum(counts.values())} traces TLC prints")
for f in failed:
    print("WRONG", f)
sys.exit(1 if failed else 0)
