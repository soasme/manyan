"""Check manyan against the TLA+ models of its algorithms (tests/tla).

usage: tla_check.py ENGINE [--tlc "TLC CMD"] [--graphs N] [--seed S] [--slow]

Each tests/tla/MCNAME.tla is a model, with its configuration after the
module as in tests/spec. The engine, and TLC when given, must check it
without error and print the same report. A line `\\* expect: NAME violated`
before the module's EXTENDS says the model must instead violate the
invariant or property NAME (the Sem models' hunts do: each is a defect the
model can see, so that its invariant is known not to be vacuous), and the
two reports must still be the same. The models named MCSlow* take minutes
and run only with --slow.

Then the engine runs on N random state graphs, and the search it did must
be one the model BFS allows: the model (checked by TLC when given, else by
the engine) must reach the engine's result. A violation fixes the length
of its trace; a search without error fixes the counts and the depth.
Last, manyan -fmt must print each of MCFmt's expressions as Fmt's Text
does.
The models, then the graphs, are checked as many at once as keep each
TLC's JVM, as 1000 MB, to half the machine's memory.
"""
import argparse
import random
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests"))
import spec_runner  # noqa: E402
import tmpdirs  # noqa: E402,F401  (#1744)

TLA = ROOT / "tests/tla"


def check(command, name, directory):
    done = subprocess.run(command + ["-config", name + ".cfg", name], cwd=directory,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return spec_runner.normalize(done.stdout, directory) + f"exit {done.returncode}\n"


def tlc_command(tlc):
    return tlc.split() + ["-workers", "1", "-metadir", spec_runner.metadir()]


POOL = spec_runner.workers(1000)


def expected(path):
    """What the model must report: None for no error, else the name violated."""
    found = re.search(r"^\\\* expect: (\w+) violated$", path.read_text(), flags=re.M)
    return found.group(1) if found else None


def model(engine, tlc, path):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        spec_runner.stage(path, directory)
        for other in TLA.glob("*.tla"):
            if other != path:
                (directory / other.name).write_text(other.read_text())
        mine = check(engine, path.stem, directory)
        name = expected(path)
        if name:
            ok = re.search(rf"^Error: (Invariant|Temporal property|Action property) {name} (is|was) violated", mine, re.M) is not None
        else:
            ok = "No error has been found" in mine
        if tlc:
            ok = ok and check(tlc_command(tlc), path.stem, directory) == mine
        return ok, mine


def models(engine, tlc, slow=False):
    failed = 0
    paths = [p for p in sorted(TLA.glob("MC*.tla")) if slow or not p.name.startswith("MCSlow")]
    with ThreadPoolExecutor(POOL) as pool:
        for path, (ok, mine) in zip(paths, pool.map(lambda p: model(engine, tlc, p), paths)):
            failed += not ok
            print("ok  " if ok else "FAIL", path.relative_to(ROOT))
            if not ok:
                print(mine)
    return failed


def sets(s):
    return "{" + ", ".join(map(str, sorted(s))) + "}"


def edges(s):
    return "{" + ", ".join(f"<<{m}, {n}>>" for m, n in sorted(s)) + "}"


def graph_spec(g):
    """The graph g as a spec: each option it has is a check of its own."""
    spec = (f"---- MODULE G ----\nEXTENDS Naturals\nVARIABLE s\n"
            f"Succ == <<{', '.join(sets(x) for x in g['succ'])}>>\n"
            f"Init == s \\in {sets(g['init'])}\nNext == s' \\in Succ[s]\nInv == s \\notin {sets(g['bad'])}\n"
            f"Constraint == s \\notin {sets(g['out'])}\nCut == <<s, s'>> \\notin {edges(g['cut'])}\n"
            f"Steps == [][<<s, s'>> \\notin {edges(g['wrong'])}]_s\nFirst == s \\notin {sets(g['badInit'])}\n"
            f"View == <<{', '.join(map(str, g['fp']))}>>[s]\n====\n")
    cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n"
    for key, line in (("out", "CONSTRAINT Constraint"), ("cut", "ACTION_CONSTRAINT Cut"),
                      ("wrong", "PROPERTY Steps"), ("badInit", "PROPERTY First")):
        if g[key]:
            cfg += line + "\n"
    if len(set(g["fp"])) < g["n"]:
        cfg += "VIEW View\n"
    return spec, cfg


def run_graph(engine, g):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        spec, cfg = graph_spec(g)
        (directory / "G.tla").write_text(spec)
        (directory / "G.cfg").write_text(cfg)
        out = check(engine, "G", directory)
    trace = len(re.findall(r"^State \d+:", out, flags=re.M))
    for kind, text in (("action", "Action property"), ("property", "Property First is violated"),
                       ("invariant", "Invariant Inv is violated")):
        if text in out:
            return f'result = "{kind}" /\\ trace = {trace or 1}'
    if "Deadlock reached" in out:
        return f'result = "deadlock" /\\ trace = {trace}'
    generated, distinct = map(int, re.search(r"(\d+) states generated, (\d+) distinct", out).groups())
    depth = int(re.search(r"depth of the complete state graph search is (\d+)", out).group(1))
    return (f'result = "ok" /\\ generated = {generated} /\\ Cardinality(DOMAIN seen) = {distinct}'
            f' /\\ level = {depth}')


def allowed(checker, g, outcome):
    """Whether the model BFS reaches the outcome on the graph."""
    graph = (f"[succ |-> <<{', '.join(sets(x) for x in g['succ'])}>>, init |-> {sets(g['init'])}, "
             f"bad |-> {sets(g['bad'])}, deadlock |-> TRUE, out |-> {sets(g['out'])}, cut |-> {edges(g['cut'])}, "
             f"wrong |-> {edges(g['wrong'])}, badInit |-> {sets(g['badInit'])}, "
             f"fp |-> <<{', '.join(map(str, g['fp']))}>>]")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        (directory / "BFS.tla").write_text((TLA / "BFS.tla").read_text())
        (directory / "R.tla").write_text(f"---- MODULE R ----\nEXTENDS BFS\nOne == {{{graph}}}\n"
                                         f"Other == ~({outcome})\n====\n")
        (directory / "R.cfg").write_text("CONSTANT Graphs <- One\nINIT Init\nNEXT Next\n"
                                         "INVARIANT Other\nCHECK_DEADLOCK FALSE\n")
        out = check(checker, "R", directory)
    return "Invariant Other is violated" in out


def graphs(engine, tlc, count, seed):
    """Random graphs, each with each option (constraints, action constraints,
    action and initial properties, a view) half the time."""
    rng = random.Random(seed)
    drawn = []
    for i in range(count):
        n = rng.randint(1, 6)
        nodes = range(1, n + 1)
        some = lambda p: {m for m in nodes if rng.random() < p}
        maybe = lambda make: make() if rng.random() < 0.5 else set()
        succ = [some(0.35) for _ in nodes]
        steps = {(m, k) for m in nodes for k in succ[m - 1] if k != m}   # [A]_s holds of a self-loop
        g = {"n": n, "succ": succ, "init": some(0.3) or {1}, "bad": some(0.15),
             "out": maybe(lambda: some(0.2)), "cut": maybe(lambda: {e for e in steps if rng.random() < 0.2}),
             "wrong": maybe(lambda: {e for e in steps if rng.random() < 0.1}),
             "badInit": maybe(lambda: some(0.15)),
             "fp": [rng.randint(1, n) for _ in nodes] if rng.random() < 0.5 else list(nodes)}
        drawn.append(g)

    def one(g):
        checker = tlc_command(tlc) if tlc else engine   # TLC needs a fresh metadir for each run
        outcome = run_graph(engine, g)
        return outcome, allowed(checker, g, outcome)

    failed = 0
    with ThreadPoolExecutor(POOL) as pool:
        for g, (outcome, ok) in zip(drawn, pool.map(one, drawn)):
            if not ok:
                failed += 1
                print("FAIL graph", g, "->", outcome)
    print(f"{count - failed}/{count} random graphs searched as the model allows")
    return failed


def fmt_texts(engine):
    """Whether manyan -fmt prints each of MCFmt's expressions as the model does."""
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for path in TLA.glob("*.tla"):
            (directory / path.name).write_text(path.read_text())
        spec_runner.stage(TLA / "MCFmt.tla", directory)
        (directory / "FmtTexts.tla").write_text("---- MODULE FmtTexts ----\nEXTENDS MCFmt, TLC\n"
                                                "ASSUME \\A e \\in AllExprs : PrintT(Text(e))\n====\n")
        (directory / "FmtTexts.cfg").write_text((directory / "MCFmt.cfg").read_text().split("SPECIFICATION")[0]
                                                + "INIT Init\nNEXT Next\n")
        printed = subprocess.run(engine + ["-config", "FmtTexts.cfg", "FmtTexts"], cwd=directory,
                                 stdout=subprocess.PIPE, text=True).stdout
        unquote = lambda s: re.sub(r"\\(.)", lambda m: "\n" if m.group(1) == "n" else m.group(1), s[1:-1])
        texts = sorted(unquote(line) for line in printed.splitlines() if line.startswith('"'))
        texts = [t.replace("Op ==", f"Op{k} ==", 1) for k, t in enumerate(texts)]
        (directory / "Texts.tla").write_text("---- MODULE Texts ----\nVARIABLES x, y\n\n" + "\n\n".join(texts) + "\n====\n")
        out = subprocess.run(engine + ["-fmt", "Texts.tla"], cwd=directory, stdout=subprocess.PIPE, text=True).stdout
    body = out.partition("VARIABLES x, y\n\n")[2].rpartition("\n====")[0]
    got = re.split(r"\n\n(?=Op\d+ ==)", body)
    failed = [(t, g) for t, g in zip(texts, got) if t != g] if len(got) == len(texts) else [("", out)]
    for want, have in failed[:5]:
        print("FAIL fmt: the model prints\n" + want + "\nmanyan -fmt\n" + have)
    print(f"{len(texts) - len(failed)}/{len(texts)} expressions formatted as the model formats them")
    return len(failed)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("engine")
    parser.add_argument("--tlc")
    parser.add_argument("--graphs", type=int, default=80)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--slow", action="store_true", help="also the models named MCSlow*")
    args = parser.parse_args()
    engine = [str(Path(args.engine).resolve())]
    failed = models(engine, args.tlc, args.slow) + graphs(engine, args.tlc, args.graphs, args.seed) + fmt_texts(engine)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
