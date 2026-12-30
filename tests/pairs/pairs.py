"""Specs that combine the features of features.toml, run under TLC and Manyan.

usage: pairs.py gen DIR
       pairs.py run --tlc "TLC CMD" [--shard I/N] [--out FILE] [--manyan BIN]
                    [--parallel BIN] [--again BIN] [--sem BIN] [--only SUBSTRING]
       pairs.py report FILE... [--out FILE] [--docs FILE]
       pairs.py tests --tlc "TLC CMD" FILE [--count N]

The specs are a covering array: every pair of values of two factors is in
one, and every triple of the factors of the errors, properties and config
groups, where features.toml allows them together. gen writes them in DIR;
run checks a shard of them in TLC and in Manyan's modes, shrinks each
failure to the features it needs, and writes what it found as JSON. It
compares the exit status, the first error, the distinct states and the
counterexample, and fails on a failure known.toml does not name. report merges the shards into
the coverage numbers. tests adds to tests/spec/pairs, blessed from TLC,
the specs Manyan passes that together hold the most pairs.
"""
import argparse
import itertools
import json
import os
import random
import re
import shlex
import shutil
import sys
import tempfile
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT / "tests"))
import ref_model_spec  # noqa: E402
import spec_runner  # noqa: E402
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import tmpdirs  # noqa: E402,F401  (#1744)

MODEL = tomllib.loads((HERE / "features.toml").read_text())
FACTORS = list(MODEL)
GROUP = {f: g for g, fs in {
    "errors": ["error"], "language": ["expr", "carrier"], "place": ["place"], "properties": ["property", "fairness"],
    "config": ["view", "symmetry", "constraint", "action_constraint", "replacement", "instance", "alias", "postcondition"],
}.items() for f in fs}
TRIPLED = [f for f in FACTORS if GROUP[f] in ("errors", "properties", "config")]
DEFAULT = {f: next(iter(MODEL[f])) for f in FACTORS}
VALUES = {f: [v for v in MODEL[f] if "excluded" not in MODEL[f][v]] for f in FACTORS}
EXCLUDED = [(f, v) for f in FACTORS for v in MODEL[f] if "excluded" in MODEL[f][v]]
MODES = ["plain", "workers", "jit", "ir", "again", "simulate", "validate"]


def complete(chosen):
    """A legal spec with the values of chosen, the other factors at their defaults
    where no value needs otherwise; None where there is none."""
    for factor, value in chosen.items():
        for other, allowed in MODEL[factor][value].get("needs", {}).items():
            if other not in chosen:
                for option in allowed:
                    found = complete({**chosen, other: option})
                    if found:
                        return found
                return None
            if chosen[other] not in allowed:
                return None
    return {f: chosen.get(f, DEFAULT[f]) for f in FACTORS}


def key(items):
    return tuple(sorted(items, key=lambda i: FACTORS.index(i[0])))


def required():
    """Every pair, and every triple of TRIPLED, that some legal spec has."""
    for size, factors in ((2, FACTORS), (3, TRIPLED)):
        for chosen in itertools.combinations(factors, size):
            for values in itertools.product(*(VALUES[f] for f in chosen)):
                if complete(dict(zip(chosen, values))):
                    yield tuple(zip(chosen, values))


def held(spec):
    """The tuples of required() that spec has."""
    items = key(spec.items())
    yield from itertools.combinations(items, 2)
    yield from itertools.combinations([i for i in items if i[0] in TRIPLED], 3)


def covering():
    """A covering array, built a spec at a time: the first tuple not yet in one,
    then for each other factor the value that adds the most tuples."""
    rng = random.Random(1)
    wanted = list(required())
    rng.shuffle(wanted)
    missing = set(wanted)
    specs = []

    def gain(chosen, factor, value):
        others = [i for i in chosen.items() if i[0] != factor]
        new = sum(key([(factor, value), o]) in missing for o in others)
        if factor in TRIPLED:
            tripled = [o for o in others if o[0] in TRIPLED]
            new += sum(key([(factor, value), a, b]) in missing for a, b in itertools.combinations(tripled, 2))
        return new

    for target in wanted:
        if target not in missing:
            continue
        best, most = None, 0
        for _ in range(4):
            chosen = dict(target)
            for factor in rng.sample(FACTORS, len(FACTORS)):
                if factor in chosen:
                    continue
                options = [v for v in VALUES[factor] if complete({**chosen, factor: v})]
                rng.shuffle(options)
                chosen[factor] = max(options, key=lambda v: gain(chosen, factor, v))
            new = sum(t in missing for t in held(chosen))
            if new > most:
                best, most = chosen, new
        specs.append({f: best[f] for f in FACTORS})
        missing.difference_update(held(best))
    left = set(wanted).difference(t for s in specs for t in held(s))
    assert not left, f"not covered: {sorted(left)[:5]}"
    return specs


def active(spec):
    return [(f, spec[f]) for f in FACTORS if spec[f] != DEFAULT[f]]


def uncommented(module):
    """module without its comments, a fifth of its lines, which tests/spec keeps copies of."""
    while module != (module := re.sub(r"\(\*(?:(?!\(\*|\*\)).)*\*\)", "", module, flags=re.S)):
        pass
    module = re.sub(r"\\\*.*", "", module)
    return "".join(line.rstrip() + "\n" for line in module.splitlines() if line.strip())


def render(spec, name="P"):
    """spec's modules: {file name: text}, its configuration after module name."""
    value = lambda f: MODEL[f][spec[f]]
    error, place, prop, instance = value("error"), spec["place"], value("property"), spec["instance"]

    def expr(i):
        hole = f"({i} % 2)"
        if "code" in error:
            hole = f"(IF {i} = 1 THEN {error['code']} ELSE {i} % 2)".replace("{i}", i)
        inner = value("expr")["code"].replace("{h}", hole)
        return "(" + value("carrier")["code"].replace("{l}", inner).replace("{i}", i) + ")"

    def right(i="x"):
        """That the expression is what every fragment of it is: i % 2."""
        return f"{expr(i)} = {i} % 2"

    def q(at, i="x"):
        return right(i) if place in (at, "next_and_" + at) else "TRUE"
    in_next = place == "next" or place.startswith("next_and_")

    on = lambda f: spec[f] != DEFAULT[f]
    symmetry = on("symmetry")
    helper = "HelperS" if instance == "substitution" else "Helper"
    named = instance in ("extends", "named", "substitution")
    folds = "fold" in (spec["expr"], spec["carrier"])
    extends = "EXTENDS Integers, Sequences, FiniteSets, TLC, Bags" + ", FiniteSetsExt" * folds
    lines = [extends + (", Helper" if instance == "extends" else "")]
    if symmetry:
        lines.append("CONSTANT S")
    lines.append("VARIABLES x, y" + (", z" if symmetry else ""))
    if named:
        lines.append(f"B == INSTANCE {helper}" + (" WITH h <- x" if instance == "substitution" else ""))
    if instance == "unnamed":
        lines.append("INSTANCE Helper")
    if instance == "none":
        lines += ["Lim == 2", "Ok(n) == n < Lim"]
    if instance in ("named", "substitution"):
        lines += ["Lim == B!Lim", "Ok(n) == B!Ok(n)"]
    lines += ["LimR == 1", f"Bad(n) == {'B!Ok(n)' if named else 'n < 2'} \\/ n \\in {{2, 3}}"]
    for factor in ("expr", "carrier", "property"):
        lines += value(factor).get("defs", "").splitlines()
    init = ["x = 0", f"y = {expr('1') if place == 'init' else 0}"] + [right("1")] * (place == "init") + ["z \\in S"] * symmetry
    step = ["Ok(x)"] + [right()] * (place == "guard") + ["x' = x + 1",
            f"y' = {expr('x') if in_next else 'x % 2'}"] + [right()] * in_next + ["z' \\in S \\ {z}"] * symmetry
    reset = ["~Ok(x)", "x' = 0", "y' = y"] + ["UNCHANGED z"] * symmetry
    lines.append("vars == <<x, y" + (", z" if symmetry else "") + ">>")
    lines.append("Init == " + " /\\ ".join(init))
    lines.append("Step == " + " /\\ ".join(step))
    lines.append("Reset == " + " /\\ ".join(reset))
    lines.append("Next == " + prop.get("next", "Step \\/ Reset"))
    fairness = value("fairness").get("code", "").replace("{q}", q("fairness"))
    lines.append("Spec == Init /\\ [][Next]_vars" + (f" /\\ {fairness}" if fairness else ""))
    cfg = ["SPECIFICATION Spec"] + ["CONSTANT S = {s1, s2}", "SYMMETRY Sym"] * symmetry
    if symmetry:
        lines.append("Sym == Permutations(S)")
    if on("replacement"):
        cfg.append("CONSTANT " + value("replacement")["cfg"].replace("{helper}", helper))
    invariants = []
    if "invariant" in prop:
        lines.append("Inv == " + prop["invariant"].replace("{q}", q("property")))
        invariants.append("Inv")
    if place in ("invariant", "enabled"):
        lines.append("Val == " + (right() if place == "invariant" else f"ENABLED (x' = {expr('x')} /\\ x' = x % 2)"))
        invariants.append("Val")
    cfg += [f"INVARIANT {i}" for i in invariants]
    if "property" in prop:
        lines.append("Prop == " + prop["property"].replace("{q}", q("property")))
        cfg.append("PROPERTY Prop")
    if on("view"):
        lines.append("View == <<x % 2, y" + (f", IF {right()} THEN 0 ELSE x" if place == "view" else "") + ">>")
        cfg.append("VIEW View")
    for factor, name_, section in (("constraint", "Con", "CONSTRAINT"), ("action_constraint", "ACon", "ACTION_CONSTRAINT")):
        if on(factor):
            lines.append(f"{name_} == {value(factor)['code']} /\\ {q(factor)}")
            cfg.append(f"{section} {name_}")
    if on("alias"):
        lines.append("Alias == [x |-> x, y |-> y" + (f", v |-> {expr('x')}" if place == "alias" else "") + "]")
        cfg.append("ALIAS Alias")
    if on("postcondition"):
        lines.append(f"Post == TLCGet(\"stats\").distinct > 0 /\\ {q('postcondition', '1')}")
        cfg.append("POSTCONDITION Post")
    if place == "assume":
        lines.append(f"ASSUME {q('assume', '1')}")

    def module(name, body):
        return f"---- MODULE {name} ----\n" + "\n".join(body) + "\n====\n"

    files = {f"{name}.tla": module(name, lines) + "\n".join(cfg) + "\n"}
    if instance != "none":
        ok = "Ok(n) == n < Lim" + (" /\\ h >= 0" if instance == "substitution" else "")
        files[f"{helper}.tla"] = module(helper, ["EXTENDS Integers"] + ["VARIABLE h"] * (instance == "substitution") +
                                        ["Lim == 2", ok, "Id(a) == a"])
    if spec["property"].startswith("refinement"):
        files["Abs.tla"] = module("Abs", ["EXTENDS Integers", "VARIABLE a",
                                         "ASpec == a = 0 /\\ [][a' = a + 1 \\/ a' = 0]_a",
                                         "BadSpec == a = 0 /\\ [][a' = a + 1]_a"])
    if folds:   # CommunityModules', which TLC has on its class path and Manyan does not
        community = max(ROOT.glob(".obj/CommunityModules-*"))
        for other in ("FiniteSetsExt", "Folds", "Functions"):
            files[f"{other}.tla"] = uncommented((community / f"{other}.tla").read_text())
    return files


# Errors TLC reports as a verdict; any other is an evaluation error.
VERDICT = re.compile(r"^Error: (Invariant \S+ is violated|Deadlock reached|Temporal propert|Action property .* is violated"
                     r"|Property \S+ is violated|The behavior up to this point|The following behavior|The postcondition)")
SAFETY = re.compile(r"Error: (Invariant \S+ is violated|Deadlock reached|Action property .* is violated)")
DISTINCT = re.compile(r"(\d+) distinct states found")


def signature(output):
    """What is compared of a normalized output: its exit status, the first
    error with the two lines that follow it, the distinct states, and the
    counterexample: each state's variables, then where a liveness one ends."""
    lines = output.splitlines()
    error = []
    for i, line in enumerate(lines):
        if line.startswith("Error: ") and not line.startswith("Error: The behavior up to"):
            error = [line]
            for more in lines[i + 1:i + 3]:
                if not more or more.startswith(("Error: ", "State ", "exit ")) or DISTINCT.search(more):
                    break
                error.append(more)
            break
    found = DISTINCT.findall(output)
    exit_ = re.findall(r"^exit (\S+)$", output, re.M)
    return {"exit": exit_[-1] if exit_ else "?", "error": "\n".join(error), "distinct": int(found[-1]) if found else None,
            "trace": trace(lines)}


def trace(lines):
    """The states of the counterexample in lines, as each one's variable lines
    joined, then the end of a liveness one (`Back to state N`, `Stuttering`);
    the positions of their actions are left out, tests/spec pins them."""
    states = []
    start = next((i for i, line in enumerate(lines) if line.startswith("State 1: ")), len(lines))
    for line in lines[start:]:
        if re.match(r"State \d+: Stuttering", line):
            return states + ["Stuttering"]
        elif re.match(r"State \d+: ", line):
            states.append("")
        elif line.startswith("Back to state "):
            return states + [line.split(":")[0]]
        elif line.startswith("/\\ "):
            states[-1] += line + "\n"
        elif line:
            break
    return states


class Checker:
    def __init__(self, args):
        self.tlc = shlex.split(args.tlc)
        self.manyan = str(Path(args.manyan).resolve())
        self.parallel = str(Path(args.parallel).resolve()) if args.parallel else self.manyan
        self.again = str(Path(args.again).resolve()) if args.again else None
        self.sem = str(Path(args.sem).resolve()) if args.sem else None
        self.cache = {}

    def run(self, directory, command, env=()):
        """command checking P in a copy of directory: its normalized output and exit status."""
        with tempfile.TemporaryDirectory() as tmp:
            here = Path(tmp).resolve()
            shutil.copytree(directory, here, dirs_exist_ok=True)
            prefix = ["env", *env] if env else []
            _, out, code, killed = spec_runner.guarded(prefix + command + ["-config", "P.cfg", "P"], here, 120, 1500)
            if killed:
                out, code = killed + "\n", "killed"
            trace = here / "trace.json"
            return spec_runner.normalize(out, here, nested=False) + f"exit {code}\n", trace.read_text() if trace.exists() else None

    def oracle(self, directory, options=()):
        command = self.tlc[:1] + ["-XX:+UseSerialGC", "-Xmx1g", "-XX:TieredStopAtLevel=1"] + self.tlc[1:]
        return self.run(directory, command + ["-workers", "1", *options])[0]

    def check(self, spec, modes=MODES):
        """TLC's run of spec, and {mode: what differs; None where nothing does,
        False where the mode could not judge}."""
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            for name, text in render(spec).items():
                (directory / name).write_text(text)
            (directory / "P.cfg").write_text((directory / "P.tla").read_text().split("\n====\n")[1])
            tlc = self.oracle(directory)
            want = signature(tlc)
            found = {}
            for mode in modes:
                found[mode] = False if want["exit"] == "killed" else self.mode(mode, directory, spec, tlc, want)
            return tlc, found

    def mode(self, mode, directory, spec, tlc, want):
        if mode == "validate":
            return self.validate(directory, spec)
        command, env, oracle = [self.manyan], (), tlc
        if mode == "workers":
            command = [self.parallel, "-workers", "4"]
        elif mode == "jit":
            command, env = command + ["-jit"], ("MANYAN_JIT_AFTER=0",)
        elif mode == "ir":
            command += ["-ir-roundtrip"]
        elif mode == "again":
            command = [self.again]
        elif mode == "simulate":
            options = ["-simulate", "num=4", "-depth", "8", "-seed", "1"]
            command += options
            oracle = self.oracle(directory, options)
            want = signature(oracle)
            # TLC's simulator crashing, as on the VIEW or a trace it prints
            # after a violation: nothing to compare.
            if want["exit"] == "killed" or "NullPointerException" in oracle or \
                    want["exit"] == "255" and re.search(r"^Error: (Invariant|Deadlock|Temporal|Action property)", oracle, re.M):
                return False
        elif mode == "sem":
            return self.judge(directory, tlc)
        output = self.run(directory, command, env)[0]
        if mode == "ir" and "Outside the IR: " in output:
            return False
        got = signature(output)
        compared = {"exit": True, "error": mode != "workers", "distinct": mode != "simulate", "trace": mode != "simulate"}
        if mode == "workers":
            compared["distinct"] = want["exit"] == "0"
            got["error"], want = got["error"].split("\n")[0], {**want, "error": want["error"].split("\n")[0]}
            compared["error"] = True
            # Four workers explore a level in any order: only a breadth-first
            # safety error has a trace of one length.
            if SAFETY.match(want["error"]):
                got["trace"], want["trace"] = len(got["trace"]), len(want["trace"])
            else:
                compared["trace"] = False
        differs = [k for k, c in compared.items() if c and got[k] != want[k]]
        if "-jit: the generated code was not built or loaded" in output:
            differs.append("jit")
            want, got = {**want, "jit": "on"}, {**got, "jit": "off"}
        if not differs:
            return None
        return {"differs": differs, "tlc": {k: want[k] for k in differs}, "manyan": {k: got[k] for k in differs},
                "output": output[-3000:], "oracle": oracle[-3000:]}

    def validate(self, directory, spec):
        """-validateTrace on a behavior TLC prints, which it must take, and on the
        same with a last state no behavior has, which it must not."""
        if spec["error"] != "none":
            return False
        with tempfile.TemporaryDirectory() as tmp:
            other = Path(tmp)
            shutil.copytree(directory, other, dirs_exist_ok=True)
            module, cfg = (other / "P.tla").read_text().split("\n====\n")
            # CONSTRAINT goes too: TLC's behavior may end in a state outside it.
            left = ("INVARIANT", "PROPERTY", "ALIAS", "POSTCONDITION", "CONSTRAINT")
            cfg = [l for l in cfg.splitlines() if not l.startswith(left)]
            (other / "P.tla").write_text(module + "\nTraced == x < 1\n====\n")
            (other / "P.cfg").write_text("\n".join(cfg + ["INVARIANT Traced"]) + "\n")
            command = self.tlc + ["-workers", "1", "-dumpTrace", "json", "trace.json"]
            _, dumped = self.run(other, command)
            if not dumped:
                return False
            states = [s for _, s in json.loads(dumped)["counterexample"]["state"]]
            (other / "P.tla").write_text(module + "\n====\n")
            (other / "P.cfg").write_text("\n".join(cfg) + "\n")
            for trace, expected in ((states, "0"), (states[:-1] + [{**states[-1], "x": 77}], "12")):
                (other / "trace.ndjson").write_text("".join(json.dumps(s) + "\n" for s in trace))
                output = self.run(other, [self.manyan, "-validateTrace", "trace.ndjson"])[0]
                got = signature(output)["exit"]
                if got != expected:
                    return {"differs": ["exit"], "tlc": {"exit": expected}, "manyan": {"exit": got},
                            "output": output[-3000:], "oracle": dumped[-3000:]}
        return None

    def judge(self, directory, tlc):
        """manyan-sem's verdict against TLC's: None where they agree or either gives none."""
        want = ref_model_spec.expected(tlc, [])
        cfg = (directory / "P.cfg").read_text()
        if want is None or "SYMMETRY" in cfg or "VIEW" in cfg:
            return False
        _, text, _, killed = spec_runner.guarded([self.sem, "model", "P.tla", "P.cfg"], directory, 20, 1500)
        got = None if killed else ref_model_spec.verdict(text.strip().split("\n"))
        if not isinstance(got, dict) or "cut" in got and not ref_model_spec.errors(got, []):
            return False
        opens = [p for p in got.get("properties", {}).values() if p not in ("holds", "violated")]
        if opens:
            return False
        why = ref_model_spec.compare(want, got, [])
        return why and {"differs": ["verdict"], "tlc": {"verdict": why}, "manyan": {"sem": text[-1000:]},
                        "output": text[-3000:], "oracle": tlc[-3000:]}


def classify(spec, tlc):
    """Which features of spec TLC's run reached: all, but those it did not."""
    errors = [l for l in tlc.splitlines() if l.startswith("Error: ") and not VERDICT.match(l)]
    exit_ = signature(tlc)["exit"]
    if "The spec is trivially false" in tlc:   # TLC's answer to this property
        return [("property", spec["property"])], "verdict"
    if exit_ in ("150", "151", "killed") or "cannot handle the temporal formula" in tlc:
        return [], "rejected"
    if errors and spec["error"] == "none":
        return [], "unintended"
    reached = dict(active(spec))
    lost = []
    if not errors:
        lost.append("error")
        if exit_ != "0":   # the run stopped: no postcondition
            lost.append("postcondition")
            if spec["place"] == "postcondition":
                lost += ["place", "expr", "carrier"]
        if spec["place"] == "alias" and "State 1:" not in tlc:
            lost += ["place", "expr", "carrier"]
    elif spec["place"] in ("init", "assume"):   # before any state is explored
        lost = [f for f in reached if f not in ("error", "place", "expr", "carrier")
                and not (f == "instance" and spec["carrier"] == "instance_operator")]
    elif spec["place"] != "postcondition":
        lost.append("postcondition")
    if "State 1:" not in tlc:   # an alias prints in a behavior
        lost.append("alias")
    return [(f, v) for f, v in reached.items() if f not in lost], "error" if errors else "verdict"


def known():
    path = HERE / "known.toml"
    return tomllib.loads(path.read_text()).get("bug", []) if path.exists() else []


def matches(bug, spec, mode, detail):
    """Whether a failure is the one bug names: its features, what differs, and
    where bug says, TLC's and Manyan's exit statuses."""
    if "exit" in bug and [detail[side].get("exit") for side in ("tlc", "manyan")] != bug["exit"]:
        return False
    return (mode in bug.get("modes", MODES + ["sem"]) and set(detail["differs"]) <= set(bug["differs"])
            and all(spec[f] in (v if isinstance(v, list) else [v]) for f, v in bug["when"].items()))


def shrink(checker, spec, mode, detail):
    """spec with each feature left out that it fails alike without."""
    alike = lambda d: d and (d["differs"], d["tlc"].get("exit"), d["manyan"].get("exit")) == \
        (detail["differs"], detail["tlc"].get("exit"), detail["manyan"].get("exit"))
    while True:
        for factor, _ in active(spec):
            fewer = complete({f: v for f, v in active(spec) if f != factor})
            if fewer and fewer != spec and alike(checker.check(fewer, [mode])[1][mode]):
                spec = fewer
                break
        else:
            return spec


def run(args):
    shard, of = map(int, args.shard.split("/"))
    specs = covering()
    specs += [complete({f: v}) for f, v in EXCLUDED]
    numbered = list(enumerate(specs))[shard::of]
    if args.only:
        numbered = [(n, s) for n, s in numbered if args.only in str(s)]
    checker = Checker(args)
    modes = [m for m in MODES if m != "again" or checker.again] + ["sem"] * bool(checker.sem)
    rows, failures = [], []

    def one(item):
        number, spec = item
        return number, spec, *checker.check(spec, modes)

    bugs = known()
    with ThreadPoolExecutor(spec_runner.workers(1500, os.cpu_count() or 2)) as pool:
        for number, spec, tlc, found in pool.map(one, numbered):
            reached, how = classify(spec, tlc)
            failed = [m for m, f in found.items() if f]
            rows.append({"number": number, "spec": spec, "how": how, "reached": reached, "failed": failed,
                         "modes": [m for m, f in found.items() if f is not False]})
            if failed:
                failures.append((spec, {m: found[m] for m in failed}))
    # Each failure shrunk to the features it needs: once for the specs that have
    # them, and once for the modes that fail alike.
    minimal, new = [], []
    for spec, found in failures:
        todo = []
        for mode, detail in found.items():
            bug = next((b for b in bugs if matches(b, spec, mode, detail)), None)
            if bug:
                features = [(f, spec[f]) for f in bug["when"]]
                minimal.append({"issue": bug["issue"], "mode": mode, "features": features, "spec": spec, **detail})
            elif not any(m == mode and set(f) <= set(active(spec)) and d["differs"] == detail["differs"] for m, f, d in new):
                todo.append(mode)
        while todo:
            small = shrink(checker, spec, todo[0], found[todo[0]])
            again = checker.check(small, todo)[1]
            again[todo[0]] = again[todo[0]] or found[todo[0]]
            for mode in [m for m in todo if again[m]]:
                if not any(m == mode and f == active(small) for m, f, _ in new):
                    new.append((mode, active(small), again[mode]))
                todo.remove(mode)
    for mode, features, detail in new:
        minimal.append({"issue": None, "mode": mode, "features": features, "spec": complete(dict(features)), **detail})
        print(f"FAIL {mode} {dict(features)}: {detail['differs']}\n  TLC    {detail['tlc']}\n  Manyan {detail['manyan']}", flush=True)
    result = {"shard": args.shard, "modes": modes, "rows": rows, "failures": minimal}
    if args.out:
        Path(args.out).write_text(json.dumps(result, indent=1) + "\n")
    print(f"{len(rows)} specs, {len(failures)} failing specs, {len(new)} new minimal failures")
    return 1 if new else 0


def coverage(shards):
    """The pairs of features (of two factors, or of a factor and a mode): how
    many are legal, how many TLC refereed, how many of those a failure needs."""
    rows = [r for s in shards for r in s["rows"]]
    modes = shards[0]["modes"]
    failures = [f for s in shards for f in s["failures"]]
    feature = lambda i: (i[0], i[1]) if i[1] != DEFAULT[i[0]] else None
    legal = {t for t in required() if len(t) == 2 and all(map(feature, t))}
    legal |= {((f, v), ("mode", m)) for f in FACTORS for v in VALUES[f][1:] for m in modes}
    covered = set()
    for row in rows:
        reached = key(map(tuple, row["reached"]))
        covered.update(itertools.combinations(reached, 2))
        covered.update((i, ("mode", m)) for i in reached for m in row["modes"])
    failing = set()
    for failure in failures:
        needs = [tuple(i) for i in failure["features"]]
        needs += [("mode", failure["mode"])] * (failure["mode"] != "plain")
        failing.update(p for p in legal if set(needs) <= set(p) or set(p) <= set(needs))
    groups = lambda p: tuple(sorted({"mode": "engine"}.get(f, GROUP.get(f)) for f, _ in p))
    table = {}
    for pair in legal:
        row = table.setdefault(" x ".join(groups(pair)), [0, 0, 0])
        row[0] += 1
        row[1] += pair in covered
        row[2] += pair in failing and pair in covered
    triples = [t for t in required() if len(t) == 3 and all(map(feature, t))]
    reached = [set(map(tuple, r["reached"])) for r in rows]
    return {
        "specs": len(rows), "modes": modes,
        "how": {h: sum(r["how"] == h for r in rows) for h in ("verdict", "error", "rejected", "unintended")},
        "pairs": {"legal": len(legal), "covered": len(covered & legal), "failing": len(failing & covered)},
        "triples": {"legal": len(triples), "covered": sum(any(set(t) <= r for r in reached) for t in triples)},
        "groups": {g: dict(zip(("legal", "covered", "failing"), n)) for g, n in sorted(table.items())},
        "uncovered": sorted(" + ".join(f"{f}={v}" for f, v in p) for p in legal - covered),
        "excluded": [{"feature": f"{f}={v}", "why": MODEL[f][v]["excluded"]} for f, v in EXCLUDED],
        "failures": failures,
    }


def report(args):
    shards = [json.loads(Path(f).read_text()) for f in args.files]
    result = coverage(shards)
    if args.out:
        Path(args.out).write_text(json.dumps(result, indent=1) + "\n")
    lines = ["| groups | legal pairs | covered | failing |", "|---|---:|---:|---:|"]
    lines += [f"| {g} | {n['legal']} | {n['covered']} | {n['failing']} |" for g, n in result["groups"].items()]
    lines.append("| all | {legal} | {covered} | {failing} |".format(**result["pairs"]))
    table = "\n".join(lines) + "\n"
    print(table + f"{result['specs']} specs, {result['how']}, triples {result['triples']}")
    if args.docs:
        docs = Path(args.docs)
        head = docs.read_text().split("<!-- table -->")[0]
        docs.write_text(head + "<!-- table -->\n\n" + table + "\n"
                        f"{result['specs']} specs. Triples of errors, properties and configuration: "
                        f"{result['triples']['covered']} of {result['triples']['legal']} covered.\n")
    stale = [b["issue"] for b in known() if not any(f["issue"] == b["issue"] for f in result["failures"])]
    if stale:
        print(f"known.toml: {stale} fail no longer; remove them")
    return 1 if stale or any(f["issue"] is None for f in result["failures"]) else 0


def tests(args):
    """Adds to tests/spec/pairs the specs that add the most pairs, of those
    whose whole output, not only what run compares, is TLC's."""
    rows = json.loads(Path(args.file).read_text())["rows"]
    pairs = lambda r: set(itertools.combinations(key(map(tuple, r["reached"])), 2))
    passing = [r for r in rows if not r["failed"] and r["how"] in ("verdict", "error")]
    left = set().union(*map(pairs, passing))
    target = spec_runner.SPEC / "pairs"
    shutil.rmtree(target, ignore_errors=True)
    target.mkdir()
    chosen, differ = 0, []
    while left and chosen < args.count:
        row = max(passing, key=lambda r: len(left & pairs(r)))
        passing.remove(row)
        name = f"pairs_{chosen:02}"
        files = render(row["spec"], name)
        head = "\\* " + ", ".join(f"{f}={v}" for f, v in active(row["spec"])) + "\n"
        path = target / f"{name}.tla"
        path.write_text(head + files.pop(path.name))
        others = target / f"{name}.files"
        if files:
            others.mkdir()
            for other, text in files.items():
                (others / other).write_text(text)
        out = spec_runner.run(spec_runner.oracle_command(args.tlc), path, 2000)
        if spec_runner.run([str(Path(args.manyan).resolve())], path, 1000) == out:
            path.with_suffix(".out").write_text(out)
            left -= pairs(row)
            chosen += 1
        else:
            differ.append(dict(active(row["spec"])))
            path.unlink()
            shutil.rmtree(others, ignore_errors=True)
    for spec in differ:
        print("output differs:", spec)
    print(f"{chosen} tests in {target.relative_to(ROOT)}, {len(differ)} left out as Manyan's output differs")
    return 0


def gen(args):
    specs = covering()
    for n, spec in enumerate(specs):
        directory = Path(args.dir) / f"{n:04}"
        directory.mkdir(parents=True, exist_ok=True)
        for name, text in render(spec).items():
            (directory / name).write_text(text)
    print(f"{len(specs)} specs")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("gen").add_argument("dir")
    r = sub.add_parser("run")
    r.add_argument("--tlc", required=True)
    r.add_argument("--manyan", default=str(ROOT / "manyan"))
    r.add_argument("--parallel")
    r.add_argument("--again")
    r.add_argument("--sem")
    r.add_argument("--shard", default="0/1")
    r.add_argument("--out")
    r.add_argument("--only", default="")
    p = sub.add_parser("report")
    p.add_argument("files", nargs="+")
    p.add_argument("--out")
    p.add_argument("--docs")
    t = sub.add_parser("tests")
    t.add_argument("--tlc", required=True)
    t.add_argument("file")
    t.add_argument("--manyan", default=str(ROOT / "manyan"))
    t.add_argument("--count", type=int, default=60)
    args = parser.parse_args()
    return {"gen": gen, "run": run, "report": report, "tests": tests}[args.command](args)


if __name__ == "__main__":
    sys.exit(main())
