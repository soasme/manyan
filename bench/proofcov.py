#!/usr/bin/env python3
"""How many of manyan-sem's verdicts are theorems: `manyan-sem proof` over
three corpora, one JSON row per verdict.

  proofcov.py list   --examples DIR --tlaps DIR --pairs DIR > models.json
  proofcov.py run    --models models.json --examples DIR --tlaps DIR --pairs DIR
                     --lib D1:D2 --shard I --shards N --out DIR
                     [--sem BIN] [--cap S] [--mb MB] [--budget S] [--jobs N]
  proofcov.py report OUT.json OUT.md SHARD.json...
  proofcov.py test

The corpora: tlaplus/Examples' models that full-bench checks; the pair
specs of tests/pairs (written to --pairs by list); and the models of
TLAPS-Bench's modules (bench/tlapsbench/modules.txt): a .cfg beside one,
or of a module that extends or instantiates it, in TLAPS-Bench or in the
Examples directory it was taken from (Apalache's models aside). Each model runs under a wall cap
(--cap) and a resident memory cap (--mb); past the shard's --budget
seconds, the models left count as timeouts. A model in several corpora
runs once; its verdicts count in each, and once in all. Run from the
repository root.
"""
import json, os, re, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "bench"), str(ROOT / "tests"), str(ROOT / "tests/pairs")]
import spec_runner  # noqa: E402

SEM = ROOT / ".lake/build/bin/manyan-sem"
STATUSES = ["proved as written", "proved", "proved where it holds", "not proved",
            "undefined", "unknown", "error", "timeout"]


# --- the corpora --------------------------------------------------------------

def examples_models(examples):
    import examples as ex   # bench/examples.py: the models full-bench checks
    return [{"corpus": "examples", "model": m["path"].removeprefix("specifications/").removesuffix(".cfg"),
             "tla": module["path"], "cfg": m["path"]} for module, m in ex.models(examples, "", "00:10:00")]


def pairs_models(pairs):
    import pairs as pr   # tests/pairs/pairs.py: its covering array
    out = []
    for n, spec in enumerate(pr.covering()):
        d = pairs / f"{n:04}"
        d.mkdir(parents=True, exist_ok=True)
        for name, text in pr.render(spec).items():
            (d / name).write_text(text)
        (d / "P.cfg").write_text((d / "P.tla").read_text().split("\n====\n")[1])
        out.append({"corpus": "pairs", "model": f"{n:04}", "tla": f"{n:04}/P.tla", "cfg": f"{n:04}/P.cfg"})
    return out


def uses(tla, name):
    """Whether the module tla is name or names it in an EXTENDS or INSTANCE."""
    if tla.stem == name:
        return True
    text = tla.read_text(errors="replace")
    return bool(re.search(r"\bINSTANCE\s+%s\b" % re.escape(name), text) or any(
        name in re.split(r"[\s,]+", e) for e in re.findall(r"\bEXTENDS\b([^\n]*)", text)))


def tlaps_models(tlaps, examples):
    """Of each module of TLAPS-Bench, the models of it, each model once."""
    out, seen = [], set()
    for rel in (ROOT / "bench/tlapsbench/modules.txt").read_text().split():
        d, name = rel.split("/")[0], Path(rel).stem
        # beside it in TLAPS-Bench
        for cfg in sorted((tlaps / "source" / d).rglob("*.cfg")):
            tla = cfg.with_suffix(".tla")
            if tla.exists() and uses(tla, name) and str(cfg) not in seen:
                seen.add(str(cfg))
                out.append({"corpus": "tlaps", "model": f"{rel}:{cfg.relative_to(tlaps / 'source')}", "root": "tlaps",
                            "tla": str(tla.relative_to(tlaps)), "cfg": str(cfg.relative_to(tlaps))})
        # in the Examples directory it came from
        if d.startswith("tlaplus_examples_"):
            spec = d.removeprefix("tlaplus_examples_").replace("SpecifyingSystems_", "SpecifyingSystems/")
            manifest = examples / "specifications" / spec / "manifest.json"
            for module in json.loads(manifest.read_text())["modules"] if manifest.exists() else []:
                for m in module["models"]:
                    if m["mode"] != "symbolic" and uses(examples / module["path"], name) and m["path"] not in seen:
                        seen.add(m["path"])
                        out.append({"corpus": "tlaps", "model": f"{rel}:{m['path'].removeprefix('specifications/')}",
                                    "root": "examples", "tla": module["path"], "cfg": m["path"]})
    return out


def listing(a):
    """Each distinct (spec, cfg) once, with the corpora it is in and its name in each."""
    examples, tlaps, pairs = Path(a["examples"]), Path(a["tlaps"]), Path(a["pairs"])
    out = {}
    for e in examples_models(examples) + pairs_models(pairs) + tlaps_models(tlaps, examples):
        root = e.get("root", e["corpus"])
        out.setdefault((root, e["tla"], e["cfg"]), {"root": root, "tla": e["tla"], "cfg": e["cfg"], "in": []})["in"].append(
            [e["corpus"], e["model"]])
    return list(out.values())


# --- a line of `manyan-sem proof` ---------------------------------------------

LINE = re.compile(r"^(invariant|property|assumption) (\S+) (.*)$|^(deadlock) (.*)$")


def parse(line):
    """(kind, name, status, written, tsem, reason) of a line."""
    m = LINE.match(line)
    if m:
        kind, name, rest = (m[1], m[2], m[3]) if m[1] else (m[4], "", m[5])
    else:   # of the whole model
        kind, name, rest = "model", "", line
    mark = re.search(r" \(tsem(, spec)?\)$", rest)   # "(tsem, spec)" since #175
    tsem = mark is not None
    if mark:
        rest = rest[:mark.start()]
    for prefix, status in (("not proved: ", "not proved"), ("undefined: ", "undefined"),
                           ("unknown: ", "unknown"), ("error: ", "error")):
        if rest.startswith(prefix):
            return kind, name, status, False, tsem, rest[len(prefix):]
    written = rest.startswith("proved as written")
    status = {"proved": "proved", "proved as written": "proved as written",
              "proved where it holds": "proved where it holds",
              "proved as written where it holds": "proved where it holds"}.get(rest)
    if status and kind != "model":
        return kind, name, status, written, tsem, ""
    return kind, name, "error", False, tsem, "unread line: " + line


# the symbols of an expression TLA+ prints, and the operators ranked loosest first
TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|<<|>>_|>>|\]_|\\[A-Za-z]+|[A-Za-z0-9_$!@]+|[-+*/<>=~#.:|&^%\']+|\S')
OPEN, CLOSE = {"(", "[", "{", "<<"}, {")", "]", "}", ">>", ">>_", "]_"}
LOOSE = ["-+->", "~>", "<=>", "=>", "\\/", "/\\", "~", "=", "#", "/=", "\\in", "\\notin", "<", ">", "<=", ">=",
         "=<", "\\leq", "\\geq", "\\subseteq", "\\cup", "\\union", "\\cap", "\\intersect", "\\", "..", "+", "-",
         "*", "\\div", "%", "^", "\\o", "\\circ", "@@", ":>", "\\X", "\\times", "\\cdot", "'"]
WORDS = ["CHOOSE", "LET", "IF", "CASE", "\\AA", "\\EE", "\\A", "\\E", "ENABLED", "UNCHANGED", "SUBSET",
         "UNION", "DOMAIN", "LAMBDA", "WF_", "SF_", "[]", "<>", "~"]


def construct(e):
    """The form of an expression TLA+ prints: its outer operator or bracket."""
    e = e.strip().removesuffix("...")
    for w in WORDS:
        if e.startswith(w) and not (w[-1].isalpha() and e[len(w):len(w) + 1].isalnum()):
            return w
    toks = TOKEN.findall(e)
    depth, top, inner = 0, [], []
    for t in toks:
        if t in CLOSE:
            depth -= 1
        if depth == 0 and t in LOOSE:
            top.append(t)
        if depth == 1:
            inner.append(t)
        if t in OPEN:
            depth += 1
    if top:
        return min(top, key=LOOSE.index)
    if not toks:
        return e
    if "]_" in toks:
        return "[A]_v"
    if ">>_" in toks:
        return "<<A>>_v"
    head = toks[0]
    if head == "[":
        if "EXCEPT" in inner:
            return "[f EXCEPT ...]"
        if "|->" in inner:
            return "[x \\in S |-> e]" if "\\in" in inner else "[a |-> e]"
        return "[S -> T]" if "->" in inner else "[a : S]"
    if head == "{":
        if ":" in inner:
            return "{x \\in S : p}" if "\\in" in inner[:inner.index(":")] else "{e : x \\in S}"
        return "{a, b}"
    if head == "<<":
        return "<<a, b>>"
    if head == "(" and toks[-1] == ")":
        return construct(e[1:-1])
    if "!" in head:
        return "I!Op (a definition of an instance)"
    if len(toks) > 1 and toks[1] == "(":
        return "Op(...) (an operator applied)"
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", head) and len(toks) == 1:
        return "a name"
    return e


FIXED = [  # where the fragment stops, as Report and fragmentWhy say it: (pattern, key or None for the part's form)
    (r"an operator the configuration defines by rows", "configuration: an operator defined by rows"),
    (r"the substitution .* <- .*", "configuration: a substitution"),
    (r"the override of .*", "the override of a standard operator"),
    (r"the constant .*", "a constant's value"),
    (r"the variable .*", "a variable named BOOLEAN, Nat, Int or STRING"),
    (r"the definition \S+, a name of which .*", "a definition of a reserved name"),
    (r"\S+, defined twice", "a name defined twice"),
    (r"\S+, which applies itself through others", "definitions applying each other"),
    (r"\S+, which mentions itself", "a definition mentioning itself"),
    (r"\S+, which mentions \S+ defined after it", "a definition mentioning a later one"),
    (r"the definition \S+, of (.*)", None),
    (r"(.*) in the initial predicate", None),
    (r"(.*) in the next-state action", None),
]


def key(reason):
    """The construct a not-proved reason names."""
    if reason.endswith(" is not of the fragment"):
        part = reason.removesuffix(" is not of the fragment")
        for pattern, k in FIXED:
            m = re.fullmatch(pattern, part)
            if m:
                return k or construct(m[1])
        return construct(part)
    for pattern, k in ((r"the temporal operator (.*)", None), (r"the temporal formula .*", "a temporal formula it cannot read"),
                       (r"a CASE in a temporal formula .*", "CASE in a temporal formula"),
                       (r"\S+ applied to \d+ arguments", "an operator applied to the wrong number of arguments")):
        m = re.fullmatch(pattern, reason)
        if m:
            return k or m[1]
    return reason


# --- running --------------------------------------------------------------------

def measure(entry, roots, sem, lib, cap, mb):
    """The seconds, exit code and parsed lines of a model's `manyan-sem proof`."""
    root = roots[entry["root"]]
    tla, cfg = root / entry["tla"], root / entry["cfg"]
    secs, out, code, killed = spec_runner.guarded([sem, "-DTLA-Library=" + lib, "proof", tla.name, str(cfg)],
                                                   tla.parent, cap, mb)
    if killed:
        return secs, code, [("model", "", "timeout" if killed.endswith(" s") else "error", False, False, killed)]
    rows = [parse(l) for l in out.splitlines() if l.strip()]
    return secs, code, rows if rows or code == 0 else [("model", "", "error", False, False, f"exit {code}: " + out[-300:])]


def run(a):
    entries = json.loads(Path(a["models"]).read_text())
    mine = [e for i, e in enumerate(entries) if i % int(a["shards"]) == int(a["shard"])]
    roots = {c: Path(a[c]).resolve() for c in ("examples", "tlaps", "pairs")}
    cap, mb, budget = float(a.get("cap", 300)), int(a.get("mb", 6000)), float(a.get("budget", 18000))
    start, out = time.time(), Path(a["out"])
    out.mkdir(parents=True, exist_ok=True)
    shard = {"models": [], "verdicts": []}

    def one(e):
        if time.time() - start > budget:
            return 0, None, [("model", "", "timeout", False, False, "past the shard's budget")]
        return measure(e, roots, a.get("sem", str(SEM)), a["lib"], cap, mb)
    with ThreadPoolExecutor(int(a.get("jobs", 2))) as pool:
        for e, (secs, code, rows) in zip(mine, pool.map(one, mine)):
            at = {"in": e["in"]}
            shard["models"].append(at | {"seconds": round(secs, 1), "exit": code})
            shard["verdicts"] += [at | {"kind": k, "name": n, "status": s, "written": w, "tsem": t, "reason": r,
                                        "key": key(r) if s == "not proved" else ""} for k, n, s, w, t, r in rows]
            print(*e["in"][0], round(secs, 1), *(r[2] for r in rows), flush=True)
            (out / f"shard-{a['shard']}.json").write_text(json.dumps(shard))


# --- the report -----------------------------------------------------------------

def report(out_json, out_md, files):
    shards = [json.loads(Path(f).read_text()) for f in files]
    # a model in several corpora ran once: its verdicts count in each, and once in all
    models = sorted((m for s in shards for m in s["models"]), key=lambda m: m["in"])
    verdicts = sorted((v for s in shards for v in s["verdicts"]), key=lambda v: v["in"])
    of = lambda x, c: c == "all" or any(c == i[0] for i in x["in"])
    corpora = sorted({i[0] for m in models for i in m["in"]}) + ["all"]
    tally = {c: {s: sum(v["status"] == s for v in verdicts if of(v, c)) for s in STATUSES} for c in corpora}
    keys = {}
    for v in verdicts:
        if v["status"] == "not proved":
            keys.setdefault(v["key"], []).append(v)
    ranking = sorted(keys.items(), key=lambda kv: -len(kv[1]))
    proved = lambda t: sum(t[s] for s in STATUSES[:3])
    totals = {c: {"models": sum(of(m, c) for m in models), "verdicts": sum(tally[c].values()),
                  "theorems": proved(tally[c]), "tsem": sum(v["tsem"] for v in verdicts if of(v, c)),
                  **tally[c]} for c in corpora}
    shared = sum(len({i[0] for i in m["in"]}) > 1 for m in models)
    Path(out_json).write_text(json.dumps({"commit": os.environ.get("GITHUB_SHA", ""), "totals": totals,
                                          "unlock": {k: len(vs) for k, vs in ranking},
                                          "models": models, "verdicts": verdicts}, indent=1))
    pct = lambda n, d: f"{n} ({100 * n / d:.1f}%)" if d else "0"
    md = ["## manyan-sem proof: verdicts that are theorems", "",
          "| corpus | models | verdicts | theorems | " + " | ".join(STATUSES) + " | tsem |",
          "|---|--:|--:|--:|" + "--:|" * len(STATUSES) + "--:|"]
    for c in corpora:
        t, n = totals[c], totals[c]["verdicts"]
        md.append(f"| {c} | {t['models']} | {n} | {pct(t['theorems'], n)} | "
                  + " | ".join(pct(t[s], n) for s in STATUSES) + f" | {t['tsem']} |")
    md += ["", f"{shared} of the {len(models)} models are in more than one corpus; all counts each once. "
           "A model killed or failing counts as one verdict (`timeout`, `error`); "
           "so does a line of the whole model (`not proved: ...`, `undefined: ...`).", "",
           "### What a construct would unlock: the not-proved verdicts naming it", "",
           "| construct | verdicts | models | examples |", "|---|--:|--:|---|"]
    cell = lambda s: s.replace("|", "\\|").replace("\n", " ")
    for k, vs in ranking:
        seen = list(dict.fromkeys("/".join(v["in"][0]) for v in vs))
        ex = [next(v for v in vs if "/".join(v["in"][0]) == m) for m in seen[:2]]
        md.append(f"| `{cell(k)}` | {len(vs)} | {len(seen)} | "
                  + "<br>".join(cell(f"{'/'.join(v['in'][0])}: {v['reason'][:100]}") for v in ex) + " |")
    Path(out_md).write_text("\n".join(md) + "\n")


# --- the test -------------------------------------------------------------------

CASES = [  # lines of tests/ref/proofs.out, and of it with "(tsem)" or "(tsem, spec)" (#175)
    ("invariant NotSolved proved as written", ("invariant", "NotSolved", "proved as written", True, False, "")),
    ("deadlock proved", ("deadlock", "", "proved", False, False, "")),
    ("assumption 1 proved", ("assumption", "1", "proved", False, False, "")),
    ("property P proved as written (tsem)", ("property", "P", "proved as written", True, True, "")),
    ("property P proved (tsem)", ("property", "P", "proved", False, True, "")),
    ("property P proved as written (tsem, spec)", ("property", "P", "proved as written", True, True, "")),
    ("property P proved (tsem, spec)", ("property", "P", "proved", False, True, "")),
    ("property P proved as written where it holds (tsem)", ("property", "P", "proved where it holds", True, True, "")),
    ("property P proved where it holds", ("property", "P", "proved where it holds", False, False, "")),
    ("deadlock not proved: there is no next-state action",
     ("deadlock", "", "not proved", False, False, "there is no next-state action")),
    ("undefined: CycleBack, a module that extends or instantiates itself",
     ("model", "", "undefined", False, False, "CycleBack, a module that extends or instantiates itself")),
    ("error: K used before it is defined", ("model", "", "error", False, False, "K used before it is defined")),
]
KEYS = [
    ("the temporal operator -+->", "-+->"),
    ("x = 0 -+-> x = 1 is not of the fragment", "-+->"),
    ("[i \\in Nat |-> i] is not of the fragment", "[x \\in S |-> e]"),
    ("[i \\in Int, j \\in Int |-> i + j] is not of the fragment", "[x \\in S |-> e]"),
    ("I!B(I!A) is not of the fragment", "I!Op (a definition of an instance)"),
    ("I!Try(LAMBDA y : y' = TRUE /\\ y' = FALSE) is not of the fragment", "I!Op (a definition of an instance)"),
    ("R(n + 1) is not of the fragment", "Op(...) (an operator applied)"),
    ("h is not of the fragment", "a name"),
    ("ENABLED A in the next-state action is not of the fragment", "ENABLED"),
    ("Next in the next-state action is not of the fragment", "a name"),
    ("the definition Msg, of CHOOSE v : v \\notin Nat is not of the fragment", "CHOOSE"),
    ("the substitution Plus <- + is not of the fragment", "configuration: a substitution"),
    ("the substitution $cfg!OverLib!Size <- Len is not of the fragment", "configuration: a substitution"),
    ("the override of IsFiniteSet is not of the fragment", "the override of a standard operator"),
    ("an operator the configuration defines by rows is not of the fragment", "configuration: an operator defined by rows"),
    ("a CASE in a temporal formula whose guards are not constant, or of several TRUE", "CASE in a temporal formula"),
    ("a value it is evaluated with is not of the fragment", "a value it is evaluated with"),
    ("{x \\in S : x > 1} is not of the fragment", "{x \\in S : p}"),
    ("{f(x) : x \\in S} is not of the fragment", "{e : x \\in S}"),
    ("[f EXCEPT ![1] = 2] is not of the fragment", "[f EXCEPT ...]"),
    ("[S -> T] is not of the fragment", "[S -> T]"),
    ("x' = x + 1 is not of the fragment", "="),
    ("\\A x \\in S : x > 1 is not of the fragment", "\\A"),
    ("Op(v) is not of the fragment", "Op(...) (an operator applied)"),
]


def test():
    bad = []
    for line, want in CASES:
        if parse(line) != want:
            bad.append(f"parse({line!r}) = {parse(line)}, not {want}")
    for reason, want in KEYS:
        if key(reason) != want:
            bad.append(f"key({reason!r}) = {key(reason)!r}, not {want!r}")
    # every line of proofs.out reads, the names of its models aside
    ref = ROOT / "tests/ref"
    names = {l.split()[0] for l in (ref / "models").read_text().splitlines() if l.strip()}
    forms = set()
    for line in (ref / "proofs.out").read_text().splitlines():
        if line.strip() and line not in names:
            kind, _, status, _, _, reason = parse(line)
            if reason.startswith("unread line"):
                bad.append(reason)
            if status == "not proved" and not key(reason):
                bad.append(f"no key: {line}")
            forms.add((kind, status))
    print(f"{len(CASES) + len(KEYS)} cases; proofs.out: {len(forms)} kinds and statuses read")
    print("\n".join(bad) or "ok")
    return 1 if bad else 0


if __name__ == "__main__":
    c, args = sys.argv[1], sys.argv[2:]
    a = {k[2:]: v for k, v in zip(args[::2], args[1::2])}
    if c == "list":
        print(json.dumps(listing(a), indent=0))
    elif c == "run":
        run(a)
    elif c == "report":
        report(args[0], args[1], args[2:])
    elif c == "test":
        sys.exit(test())
