"""Check what each tlasm command of tests/tlasm.py did against the guarantees
of its design, TlasmGuarantees.tla beside this file.

tlasm.py records, for each -add, -remove, -lock and -sync, the project before
and after: what the manifests require, what the lock was made from, and the
files it lists and those of tlasm_modules/, each with its package's hash, or
"wrong" where the installed files do not have it.  check() writes them as a TLA+ module
whose assumption says each step is one the design allows, and has MANYAN
evaluate it.  """
import fnmatch
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

GUARANTEES = Path(__file__).resolve().parent / "TlasmGuarantees.tla"
STEPS = []


def load(path):
    try:
        value = json.loads(path.read_bytes().decode("utf-8", "surrogateescape"))   # bytes manyan keeps (#1656)
    except (OSError, ValueError):
        return None
    return value if isinstance(value, dict) else None


def requirements(table, member=""):
    found = set()
    for key, short in (("dependencies", "requires"), ("devDependencies", "devRequires")):
        deps = table.get(key, table.get(short)) if isinstance(table, dict) else table
        if isinstance(deps, dict):
            found |= {(f"{member}:{key}:{name}", json.dumps(spec, sort_keys=True)) for name, spec in deps.items()}
        elif deps is not None:   # not a table: no command takes it
            found.add((f"{member}:{key}", "not a table"))
    return found


def members(root, manifest):
    """The members of a workspace's manifest, as tlasm finds them."""
    def match(patterns):
        found = set()
        for pattern in patterns if isinstance(patterns, list) else []:
            if isinstance(pattern, str):
                parts = pattern.split("/")
                for path in root.glob("/".join("*" if "*" in p else p for p in parts)):
                    rel = path.relative_to(root).parts
                    if (path / "tlasm.json").exists() and all(
                            fnmatch.fnmatchcase(r, p) and (r[0] != "." or p[0] == ".") for r, p in zip(rel, parts)):
                        found.add("/".join(rel))
        return found
    space = manifest.get("workspace")
    space = space if isinstance(space, dict) else {}
    return sorted(match(space.get("members")) - match(space.get("exclude")))


def installed(there, packages):
    """The files of tlasm_modules/ each with its package's hash, if the files
    it gives there have it."""
    found = {}
    for names, want in packages:
        if all((there / n).is_file() for n in names):
            lines = "".join(f"{hashlib.sha256((there / n).read_bytes()).hexdigest()}  {n}\n" for n in names)
            if "sha256:" + hashlib.sha256(lines.encode()).hexdigest() == want:
                found |= dict.fromkeys(names, want)
    every = {p.name for p in there.iterdir() if (p.is_symlink() or not p.is_dir()) and p.name != ".tlasm-installed"} if there.is_dir() else set()
    return {(n, found.get(n, "wrong")) for n in every}


def project(root, contents=False):
    """The project at root; with contents, each file of tlasm_modules/ has its
    own bytes' hash, for a command that is not to touch them."""
    manifest = load(root / "tlasm.json")
    if manifest is None:   # none, or one no command can read
        asks = {("unreadable", "tlasm.json")} if (root / "tlasm.json").exists() else set()
    else:
        asks = requirements(manifest)
        for m in members(root, manifest):
            asks |= requirements(load(root / m / "tlasm.json") or {}, m)
    lock, locks, packages = load(root / "tlasm.lock"), [], []
    if lock is not None:
        try:
            requires = requirements(lock)
            for m, table in (lock.get("members") or {}).items():
                requires |= requirements(table, m)
            packages = [([f.rsplit("/", 1)[-1] for f in p["files"]], p["hash"]) for p in lock["packages"].values()]
            locks = [(requires, {(n, want) for names, want in packages for n in names})]
        except (AttributeError, KeyError, TypeError):   # one no command reads
            locks, packages = [({("unreadable", "tlasm.lock")}, set())], []
    there = root / "tlasm_modules"
    files = installed(there, packages)
    proven = recorded(there)
    if contents:
        files = {(n, hashlib.sha256((there / n).read_bytes()).hexdigest() if (there / n).is_file() else "") for n, _ in files}
    return asks, locks, files, proven


def recorded(there):
    """The files of tlasm_modules/ that are now as .tlasm-installed has them."""
    record = load(there / ".tlasm-installed") or {}
    def proof(f):
        if f.is_symlink():
            return "link:" + os.readlink(f)
        return hashlib.sha256(f.read_bytes()).hexdigest() if f.is_file() else None
    return {n for n, proofs in record.get("files", {}).items() if proof(there / n) in proofs}


def own(before, after):
    """before and after with the files of tlasm_modules/ that are tlasm's: what the new lock
    lists, what either lock lists with its hash, and what the record has as it is; another file,
    or one edited since, is the user's."""
    listed = {n for p in (before, after) for _, files in p[1] for n, _ in files}
    new = {n for _, files in after[1] for n, _ in files}
    proven = before[3] | after[3]
    return [(asks, locks, {f for f in there if f[0] in new or f[0] in proven or f[0] in listed and f[1] != "wrong"})
            for asks, locks, there, _ in (before, after)]


def recorder(root, args, cwd):
    """Call before a command is run in root; call what it gives with the status."""
    op = {"-add": "add", "-remove": "remove", "-lock": "lock", "-sync": "sync"}.get(args[0] if args else "")
    inside = cwd is None or root == Path(cwd) or root in Path(cwd).parents
    if not op or not inside:
        return lambda status: None
    if args[-1] in ("-locked", "-frozen"):
        op += " " + args[-1]
    keeps = op.startswith("lock")   # installs nothing
    before = project(root, keeps)
    return lambda status: STEPS.append((args, op, status, *own(before, project(root, keeps))))


def value(v):
    """v as a TLA+ expression."""
    if isinstance(v, str):
        return json.dumps(v)
    if isinstance(v, set):
        return "{" + ", ".join(map(value, sorted(v))) + "}"
    return "<<" + ", ".join(map(value, v)) + ">>"


def state(p):
    asks, locks, there = p
    locked = ", ".join(f"[requires |-> {value(r)}, files |-> {value(f)}]" for r, f in locks)
    return f"[asks |-> {value(asks)}, lock |-> <<{locked}>>, dir |-> {value(there)}]"


def check(manyan):
    """Whether every recorded step keeps the guarantees; those that do not are printed."""
    steps = ",\n".join(f"[op |-> {value(op)}, status |-> {status}, before |-> {state(b)},\n after |-> {state(a)}]"
                       for _, op, status, b, a in STEPS)
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / GUARANTEES.name).write_text(GUARANTEES.read_text())
        (Path(tmp) / "TlasmTrace.tla").write_text(
            "---- MODULE TlasmTrace ----\nEXTENDS Naturals, Sequences, TLC, TlasmGuarantees\n"
            f"Trace == <<\n{steps}>>\n"
            "Broken == {i \\in 1..Len(Trace) : LET s == Trace[i] IN ~Allowed(s.op, s.status, s.before, s.after)}\n"
            'ASSUME PrintT(<<"broken", Broken>>)\nASSUME Broken = {}\n====\n')
        (Path(tmp) / "TlasmTrace.cfg").write_text("")
        done = subprocess.run([os.path.abspath(manyan), "TlasmTrace"], cwd=tmp, capture_output=True, text=True)
    if not done.returncode:
        print(f"tlasm.py: {len(STEPS)} commands keep the guarantees of specs/tlasm")
        return True
    broken = done.stdout.partition('<<"broken", {')[2].partition("}")[0]
    for i in (broken.split(", ") if broken else []):
        args, _, status, before, after = STEPS[int(i) - 1]
        print(f"tlasm.py: {args} (exit {status}) breaks specs/tlasm\n  before {state(before)}\n  after  {state(after)}")
    if not broken:
        print(done.stdout + done.stderr)
    return False
