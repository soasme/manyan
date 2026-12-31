"""Cross a configuration feature with a run mode, where each works alone.

usage: fuzz_pairs.py ENGINE --tlc "TLC CMD" [--runs N] [--seed S] [--jobs J] [--keep DIR]
                     [--features F,...] [--modes M,...] [--only I]

Each model is one of fuzz_joints', made to have the cell's configuration
feature. The engine's plain run is compared with TLC's; the engine in the
mode is compared with TLC in the mode where TLC has it (-continue,
-simulate, -dump), else with the engine's plain run, and its trace, where
another than the plain one, is read back by TLC's -loadTrace.
"""
import argparse
import collections
import concurrent.futures
import json
import os
import random
import re
import socket
import subprocess
import sys
import tempfile
from pathlib import Path

import fuzz
import fuzz_joints
import spec_runner
import tmpdirs  # noqa: E402,F401  (#1744)

FEATURES = ["symmetry", "view", "alias", "constraint", "action_constraint", "property", "deadlock"]
MODES = ["workers", "simulate", "continue", "jit", "dump", "coverage", "fpstop", "validate", "partitions"]
SIMULATE = ["-simulate", "num=100", "-depth", "20", "-seed", "7"]
TIMEOUT = 120


class Forced(fuzz_joints.Model):
    def __init__(self, rng, feature):
        super().__init__(rng)
        self.forced = feature

    def chance(self, p, feature):
        if feature == self.forced:
            self.features.add(feature)
            return True
        return super().chance(p, feature)


def model(seed, feature, i):
    """Model i for feature: its files. CHECK_DEADLOCK is TRUE where it is the feature."""
    files, _ = Forced(random.Random(f"{seed}-{feature}-{i}"), feature).make()
    if feature == "deadlock":
        files["M.cfg"] = files["M.cfg"].replace("CHECK_DEADLOCK FALSE", "CHECK_DEADLOCK TRUE")
    return files


class Run:
    def __init__(self, raw, code, directory):
        self.raw, self.code = raw, code
        self.normal = spec_runner.normalize(raw, directory, nested=False) + f"exit {code}\n"
        self.violated = sorted(set(re.findall(r"(?:Invariant|Action property|property) (\S+) is violated", raw)
                                   + re.findall(r"(Temporal propert\w+ \w+ violated|Deadlock reached)", raw)))
        counts = re.findall(r"^(\d+) states generated, (\d+) distinct states found, (\d+) states left", raw, re.M)
        self.counts = counts[-1] if counts else None


class Case:
    """One model in one directory; the runs of it."""

    def __init__(self, engine, tlc, files, directory):
        self.engine, self.tlc, self.files, self.directory = engine, tlc, files, directory
        self.made = 0

    def fresh(self, cfg=None, extra=None):
        self.made += 1
        d = self.directory / str(self.made)
        d.mkdir()
        for f, text in {**self.files, **({"M.cfg": cfg} if cfg else {}), **(extra or {})}.items():
            (d / f).write_text(text)
        return d

    def run(self, command, options=(), d=None, env=None):
        d = d or self.fresh()
        command = command + list(options) + ["-fp", "1", "-config", "M.cfg", "M"]
        if env:
            command = ["env"] + env + command
        _, raw, code, killed = spec_runner.guarded(command, d, TIMEOUT, fuzz.MEMORY)
        return None if killed else Run(raw, code, d)

    def ours(self, options=(), **kw):
        return self.run(self.engine, options, **kw)

    def theirs(self, options=(), **kw):
        return self.run(spec_runner.oracle_command(self.tlc), options, **kw)

    def traced(self, command, options=(), cfg=None):
        """The counterexample command writes as JSON, or None."""
        d = self.fresh(cfg)
        r = self.run(command, list(options) + ["-dumpTrace", "json", "t.json"], d=d)
        path = d / "t.json"
        return r, (json.loads(path.read_text()) if r and path.exists() else None)


def summary(a, b, counts=True):
    """How two runs' verdicts differ, or None."""
    if a.code != b.code:
        return f"exit {a.code} | {b.code}"
    if a.violated != b.violated:
        return f"violated {a.violated} | {b.violated}"
    if counts and a.counts and b.counts and (a.counts != b.counts if a.code == 0 else False):
        return f"counts {a.counts} | {b.counts}"
    return None


def read_back(case, trace, want):
    """Why TLC does not take the engine's trace for a behaviour with the same error, or None."""
    d = case.fresh(extra={"t.json": json.dumps(trace)})
    r = case.theirs(["-loadTrace", "json", "t.json"], d=d)
    if r is None or r.code == want:
        return None
    return f"TLC -loadTrace of the engine's trace: exit {r.code}, not {want}"


def dumped(path):
    if not path.exists():
        return None
    blocks = re.split(r"^State \d+:.*\n", path.read_text(), flags=re.M)
    return sorted(b.strip() for b in blocks if b.strip())


def free_port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def partitioned(case):
    """A coordinator with two partitions on this machine."""
    d, port = case.fresh(), str(free_port())
    command = case.engine + ["-coordinator", port, "-partitions", "2", "-fp", "1", "-config", "M.cfg", "M"]
    with open(d / "out", "w") as out:
        coordinator = subprocess.Popen(command, cwd=d, stdout=out, stderr=subprocess.STDOUT)
        joins = [subprocess.Popen(case.engine[:1] + ["-join", f"127.0.0.1:{port}"], cwd=d, stdout=subprocess.DEVNULL,
                                  stderr=subprocess.DEVNULL) for _ in range(2)]
        try:
            code = coordinator.wait(60)
        except subprocess.TimeoutExpired:
            code = "hung"
        finally:
            for p in [coordinator, *joins]:
                if p.poll() is None:
                    p.kill()
                p.wait()
    return Run((d / "out").read_text(errors="replace"), code, d)


def check(case, mode, plain):
    """(exercised, why the mode differs or None)."""
    view = bool(re.search(r"^VIEW\b", case.files["M.cfg"], re.M))
    if mode in ("continue", "simulate"):
        options = ["-continue"] if mode == "continue" else SIMULATE
        a, b = case.ours(options), case.theirs(options)
        if a is None or b is None:
            return False, None
        if '"tlc2.TLCGlobals.simulator" is null' in b.raw:
            return False, None
        return True, fuzz.differs(a.normal, b.normal) and fuzz_joints.signature(a.normal, b.normal)
    if mode == "dump":
        da, db = case.fresh(), case.fresh()
        a, b = case.ours(["-dump", "s.dump"], d=da), case.theirs(["-dump", "s.dump"], d=db)
        if a is None or b is None:
            return False, None
        why = summary(a, plain) and "against plain: " + summary(a, plain)
        x, y = dumped(da / "s.dump"), dumped(db / "s.dump")
        if not why and a.code == b.code == 0 and x != y:
            why = f"dumped states differ: {len(x or [])} | {len(y or [])}"
        return x is not None, why
    if mode == "validate":
        cfg = re.sub(r"(?m)^ALIAS\b.*\n", "", case.files["M.cfg"])
        r, trace = case.traced(case.engine, cfg=cfg)
        states = trace and trace.get("counterexample", trace).get("state")
        if not states:
            return False, None
        lines = "".join(json.dumps(s[1]) + "\n" for s in states)
        v = case.ours(["-validateTrace", "t.ndjson"], d=case.fresh(extra={"t.ndjson": lines}))
        if v is None:
            return False, None
        if "No behavior of the specification" in v.raw or "No initial state of the specification" in v.raw:
            return True, "the engine's own trace is rejected"
        if v.code not in (0, 10, 11, 12, 13):
            return True, f"validating the engine's own trace: exit {v.code}"
        return True, None
    d = case.fresh()
    if mode == "workers":
        a = case.ours(["-workers", "4"], d=d)
    elif mode == "jit":
        a = case.ours(["-jit"], d=d, env=["MANYAN_JIT_AFTER=0"])
    elif mode == "coverage":
        a = case.ours(["-coverage", "1"], d=d)
    elif mode == "fpstop":
        a = case.ours(["-fpstop", "-metadir", "meta"], d=d)
    else:
        a = partitioned(case)
    if a is None:
        return False, None
    if re.search(r"^manyan: -\w+ cannot ", a.raw, re.M) or a.code == 1 and plain.code != 1:   # refused: the two do not go together
        return False, None
    why = summary(a, plain, counts=not (view and mode in ("workers", "partitions")))
    if not why and mode == "jit" and fuzz.untimed(a.normal) != fuzz.untimed(plain.normal):
        why = "output differs from plain"
    if not why and mode in ("workers", "partitions", "jit", "fpstop") and a.code in (10, 11, 12, 13):
        options = {"workers": ["-workers", "4"], "fpstop": ["-fpstop", "-metadir", "meta"]}.get(mode)
        if options:
            _, mine = case.traced(case.engine, options)
            _, one = case.traced(case.engine)
            if mine and mine != one:
                why = read_back(case, mine, a.code)
    return True, why


def kind_of(why):
    return re.sub(r"\d+", "N", str(why))[:120]


def differs_as(engine, tlc, files, mode, want=None):
    """Why the mode differs on files, its plain run agreeing with TLC's; None where it does not as want."""
    with tempfile.TemporaryDirectory() as tmp:
        case = Case(engine, tlc, files, Path(tmp).resolve())
        plain, theirs = case.ours(), case.theirs()
        if plain is None or theirs is None or fuzz.differs(plain.normal, theirs.normal):
            return None
        try:
            why = check(case, mode, plain)[1]
        except (OSError, ValueError, KeyError, IndexError):
            return None
        return why if why and want in (None, kind_of(why)) else None


def minimise(engine, tlc, directory, mode, budget=250):
    """Cut directory's model while its mode still differs in the same way."""
    files = {f.name: f.read_text() for f in directory.iterdir() if f.suffix in (".tla", ".cfg")}
    why = differs_as(engine, tlc, files, mode)
    if not why:
        sys.exit(f"{directory}: {mode} does not differ")
    want, tried, progress = kind_of(why), 0, True
    out = directory / "minimised"
    out.mkdir(exist_ok=True)

    def save():
        for f, text in files.items():
            (out / f).write_text(text)
        print(f"{tried} tried, {sum(map(len, files.values()))} characters", flush=True)

    save()
    while progress and tried < budget:
        progress = False
        for candidate, _ in fuzz_joints.smaller(files, []):
            if tried >= budget:
                break
            tried += 1
            if differs_as(engine, tlc, candidate, mode, want):
                files, progress = candidate, True
                save()
                break
    print(f"{tried} candidates\n{files['M.tla']}\n{files['M.cfg']}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("engine")
    parser.add_argument("--tlc", required=True)
    parser.add_argument("--runs", type=int, default=10, help="models for each feature")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--keep", type=Path, required=True)
    parser.add_argument("--library", type=Path, help="CommunityModules' modules, which TLC reads from its class path")
    parser.add_argument("--features", default=",".join(FEATURES))
    parser.add_argument("--modes", default=",".join(MODES))
    parser.add_argument("--only", type=int)
    parser.add_argument("--minimise", type=Path, help="a kept model of the mode in --modes")
    args = parser.parse_args()
    fuzz_joints.check_jar(args.tlc)
    engine = [str(Path(args.engine).resolve())]
    if args.library:
        engine.append(f"-DTLA-Library={args.library.resolve()}")
    modes = args.modes.split(",")
    if args.minimise:
        return minimise(engine, args.tlc, args.minimise, modes[0]) or 0
    cells = collections.Counter()
    found = collections.Counter()

    def one(job):
        feature, i = job
        files = model(args.seed, feature, i)
        with tempfile.TemporaryDirectory() as tmp:
            case = Case(engine, args.tlc, files, Path(tmp).resolve())
            plain, tlc = case.ours(), case.theirs()
            if plain is None or tlc is None:
                return job, files, []
            if fuzz.differs(plain.normal, tlc.normal):   # no mode is needed: fuzz_joints' kind
                return job, files, [("plain", True, fuzz_joints.signature(plain.normal, tlc.normal))]
            results = []
            for mode in modes:
                try:
                    exercised, why = check(case, mode, plain)
                except (OSError, ValueError, KeyError, IndexError) as error:
                    exercised, why = False, f"harness: {error!r}"
                results.append((mode, exercised, why))
            return job, files, results

    jobs = [(f, i) for i in ([args.only] if args.only is not None else range(args.runs)) for f in args.features.split(",")]
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        done = concurrent.futures.as_completed([pool.submit(one, j) for j in jobs])
        for n, future in enumerate(done, 1):
            (feature, i), files, results = future.result()
            if n % 20 == 0:
                print(f"{n} of {len(jobs)} models, {len(found)} kinds of difference, "
                      f"{sum(1 for f, m in cells if m in MODES and cells[f, m])} pairs covered", flush=True)
            for mode, exercised, why in results:
                cells[feature, mode] += exercised
                if not why:
                    continue
                kind = (feature, mode, re.sub(r"\d+", "N", str(why))[:120])
                found[kind] += 1
                if found[kind] == 1:
                    d = args.keep / f"{args.seed}-{feature}-{i}-{mode}"
                    d.mkdir(parents=True, exist_ok=True)
                    for f, text in files.items():
                        (d / f).write_text(text)
                    (d / "why").write_text(str(why) + "\n")
                    print(f"DIFF {d.name}: {why}", flush=True)
    total = len(args.features.split(",")) * len(modes)
    covered = sum(1 for f in args.features.split(",") for m in modes if cells[f, m])
    print(f"pairs covered {covered} of {total}, {100 * covered // total}%")
    for f in args.features.split(","):
        print(f"{f}: " + " ".join(f"{m}={cells[f, m]}" for m in modes))
    print(f"{len(found)} kinds of difference")
    return 0


if __name__ == "__main__":
    sys.exit(main())
