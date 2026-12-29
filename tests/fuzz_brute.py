"""fuzz_brute.py ENGINE [--runs N] [--seed S] [--bound B] [--keep DIR]

Liveness against a brute force: random specs over x in 0..2 and y in 0..1
with 2 to 4 actions given as edge lists, a WF/SF fairness formula, and a
temporal property mixing [], <>, ~>, ENABLED, []<><<A>>_v and [][A]_v, with state predicates nested to depth 2. The oracle
lists every lasso of at most BOUND (7) states of the constrained graph, keeps the
fair ones, and looks for one that violates the property. The engine runs
without and with -strict, under one of CONSTRAINT, ACTION_CONSTRAINT, VIEW,
INSTANCE or none, and must agree with the oracle.

Without -strict TLC's forms are all the engine accepts, so a property it
rejects as "must be of forms" is skipped. An invariant []P of states is
checked on every state found, one a constraint cuts off too, and without the
fairness, except with -strict and no constraint (docs/strict.md, row 37). [][A]_vars is checked on
every step out of a state TLC expands, also one a constraint cuts off, and without the fairness. A
top-level conjunction is checked one conjunct at a time. A
violation the oracle misses at BOUND states is searched again at BOUND + 5. SYMMETRY is not covered
(#523)."""
import argparse, os, random, subprocess, tempfile
import tmpdirs  # noqa: E402,F401  (#1744)

ap = argparse.ArgumentParser()
ap.add_argument("engine")
ap.add_argument("--runs", type=int, default=1000)
ap.add_argument("--seed", type=int, default=1)
ap.add_argument("--bound", type=int, default=7, help="longest lasso the oracle lists, in states")
ap.add_argument("--keep", default="", help="write each spec to this directory and keep it")
args = ap.parse_args()
args.engine = os.path.abspath(args.engine)   # run in scratch directories

STATES = [(x, y) for x in range(3) for y in range(2)]
MODES = ["none", "state", "action", "view", "inst"]
KEEP = {   # whether a constraint lets the step from s to t go on
    "state": lambda s, t: t[0] != 2,
    "action": lambda s, t: t[0] != s[0] + 1,
}
CFG = {"state": "CONSTRAINT C\n", "action": "ACTION_CONSTRAINT AC\n", "view": "VIEW Vw\n"}
OPS = {"and": "/\\", "or": "\\/", "imp": "=>"}


def state_pred(rng, n, d=0):
    if d > 0 and rng.random() >= 0.4:
        return (rng.choice(list(OPS)), state_pred(rng, n, d - 1), state_pred(rng, n, d - 1))
    k = rng.randrange(4)
    if k == 0: return ("x=", rng.randrange(3))
    if k == 1: return ("x#", rng.randrange(3))
    if k == 2: return ("y=", rng.randrange(2))
    return ("en", rng.randrange(n))


def combine(rng, d, leaf):
    return (rng.choice(list(OPS)), leaf(rng, d - 1), leaf(rng, d - 1))


def formula(rng, n, d):
    r = rng.random()
    if d == 0 or r < 0.2: return combine(rng, 1, lambda rng, d: state_pred(rng, n, 2))
    if r < 0.35: return ("box", formula(rng, n, d - 1))
    if r < 0.5: return ("dia", formula(rng, n, d - 1))
    if r < 0.6: return ("not", formula(rng, n, d - 1))
    if r < 0.7: return ("leads", formula(rng, n, d - 1), formula(rng, n, d - 1))
    if r < 0.75: return ("bdact", rng.randrange(n))
    if r < 0.8: return ("boxact", rng.randrange(n))
    return combine(rng, d, lambda rng, d: formula(rng, n, d))


def fairness(rng, n, d):
    r = rng.random()
    if d == 0 or r < 0.5: return (rng.choice(["WF", "SF"]), rng.randrange(n))
    if r < 0.6: return ("imp", formula(rng, n, 1), fairness(rng, n, d - 1))
    return (rng.choice(["and", "or"]), fairness(rng, n, d - 1), fairness(rng, n, d - 1))


def tla(f):
    k = f[0]
    if k == "x=": return "x = %d" % f[1]
    if k == "x#": return "x # %d" % f[1]
    if k == "y=": return "y = %d" % f[1]
    if k == "en": return "ENABLED A%d" % f[1]
    if k in OPS: return "(%s %s %s)" % (tla(f[1]), OPS[k], tla(f[2]))
    if k == "box": return "[](%s)" % tla(f[1])
    if k == "dia": return "<>(%s)" % tla(f[1])
    if k == "not": return "~(%s)" % tla(f[1])
    if k == "leads": return "(%s ~> %s)" % (tla(f[1]), tla(f[2]))
    if k == "bdact": return "[]<><<A%d>>_vars" % f[1]
    if k == "boxact": return "[][A%d]_vars" % f[1]
    return "%s_vars(A%d)" % (k, f[1])   # WF, SF


def holds(f, pos, lasso, acts):
    """f at position pos of the lasso: states, and the position the last state goes back to."""
    ls, back = lasso
    n = len(ls)
    nxt = lambda i: i + 1 if i + 1 < n else back
    def future(i):
        out = []
        while i not in out:
            out.append(i)
            i = nxt(i)
        return out
    def took(a):   # a step of <<A>>_vars on the cycle
        return any((ls[j], ls[nxt(j)]) in acts[a] and ls[j] != ls[nxt(j)] for j in range(back, n))
    def enabled(a, j):   # ENABLED <<A>>_vars
        return any(e[0] == ls[j] and e[1] != ls[j] for e in acts[a])
    h = lambda g, i=pos: holds(g, i, lasso, acts)
    k, s = f[0], ls[pos]
    if k == "x=": return s[0] == f[1]
    if k == "x#": return s[0] != f[1]
    if k == "y=": return s[1] == f[1]
    if k == "en": return any(e[0] == s for e in acts[f[1]])
    if k == "and": return h(f[1]) and h(f[2])
    if k == "or": return h(f[1]) or h(f[2])
    if k == "imp": return not h(f[1]) or h(f[2])
    if k == "not": return not h(f[1])
    if k == "box": return all(h(f[1], j) for j in future(pos))
    if k == "dia": return any(h(f[1], j) for j in future(pos))
    if k == "leads": return all(not h(f[1], j) or any(h(f[2], m) for m in future(j)) for j in future(pos))
    if k == "bdact": return took(f[1])
    if k == "boxact":   # every step is a stutter or a step of A
        return all(ls[j] == ls[nxt(j)] or (ls[j], ls[nxt(j)]) in acts[f[1]] for j in future(pos))
    cycle = range(back, n)   # WF, SF
    return took(f[1]) or not (any if k == "SF" else all)(enabled(f[1], j) for j in cycle)


def graph(acts, keep):
    """The steps the constraint keeps, and every state found: a state a step it
    rejects leads to is found, and its invariants are checked, but it has no steps."""
    steps = {s: {s} for s in STATES}   # [Next]_vars: stuttering is a step
    found, todo, expanded = {(0, 0)}, [(0, 0)], {(0, 0)}
    while todo:
        s = todo.pop()
        expanded.add(s)
        for a in acts:
            for e, t in a:
                if e == s:
                    found.add(t)
                    if keep(s, t) and t not in steps[s]:
                        steps[s].add(t)
                        todo.append(t)
    return steps, found, expanded


def lassos(steps, maxlen):
    def extend(path):
        yield path
        if len(path) < maxlen:
            for t in sorted(steps[path[-1]]):
                yield from extend(path + [t])
    for path in extend([(0, 0)]):
        for back in range(len(path)):
            if path[back] in steps[path[-1]]:
                yield path, back


def oracle(acts, fair, prop, keep, maxlen):
    """A fair lasso violating prop, or None, and whether any lasso is fair."""
    steps = graph(acts, keep)[0]
    anyfair = False
    for lasso in lassos(steps, maxlen):
        if not holds(fair, 0, lasso, acts): continue
        anyfair = True
        if not holds(prop, 0, lasso, acts): return lasso, True
    return None, anyfair


def invariant(f):
    """[]P with P of states: TLC checks it on every state found, the fairness left out."""
    def state_level(g):
        return g[0] in ("x=", "x#", "y=", "en") or g[0] in ("not", "and", "or", "imp") and all(map(state_level, g[1:]))
    return f[0] == "box" and state_level(f[1])


def invariant_violated(acts, prop, keep):
    found = graph(acts, keep)[1]
    return any(not holds(prop[1], 0, ([s], 0), acts) for s in found)


def conjuncts(f):
    """TLC checks each conjunct of a property on its own."""
    return conjuncts(f[1]) + conjuncts(f[2]) if f[0] == "and" else [f]


def step_violated(acts, a, keep):
    """[][A]_vars is checked on every step out of a state TLC expands, the fairness left out,
    and a constraint that cuts the step off does not exempt it."""
    expanded = graph(acts, keep)[2]
    return any(s in expanded and t != s and (s, t) not in acts[a] for b in acts for s, t in b)


def model(rng):
    n = rng.randint(2, 4)
    reach, acts = {(0, 0)}, []
    for _ in range(n):
        edges = set()
        for _ in range(rng.randint(1, 4)):
            edge = (rng.choice(sorted(reach)) if rng.random() < 0.9 else rng.choice(STATES), rng.choice(STATES))
            edges.add(edge)
            reach.add(edge[1])
        acts.append(edges)
    return n, acts, fairness(rng, n, 2), formula(rng, n, 3)


def source(n, acts, fair, prop):
    body = "".join(
        "A%d == \\/ FALSE\n" % i + "".join(
            "      \\/ (x = %d /\\ y = %d /\\ x' = %d /\\ y' = %d)\n" % (s + t) for s, t in sorted(a))
        for i, a in enumerate(acts))
    return ("---- MODULE F ----\nEXTENDS Naturals\nVARIABLES x, y\nvars == <<x, y>>\n%s"
            "Vw == <<y, x * 1>>\nC == x # 2\nAC == ~(x' = x + 1)\nInit == x = 0 /\\ y = 0\n"
            "Next == %s\nSpec == Init /\\ [][Next]_vars /\\ %s\nP == %s\n====\n"
            % (body, " \\/ ".join("A%d" % i for i in range(n)), tla(fair), tla(prop)))


INSTANCE = ("---- MODULE R ----\nVARIABLES a, b\nI == INSTANCE F WITH x <- a, y <- b\n"
            "Spec == I!Spec\nP == I!P\n====\n")


def run(d, strict, mode):
    cmd = [args.engine, "-deadlock", "-config", "F.cfg"] + ["-strict"] * strict + ["R" if mode == "inst" else "F"]
    p = subprocess.run(cmd, cwd=d, capture_output=True, text=True, timeout=60)
    out = p.stdout + p.stderr
    if "must be of forms" in out: return "rejected", out
    if "No error has been found" in out: return "ok", out
    return ("viol" if "violated" in out else "other"), out


skipped = {"rejected": 0, "vacuous": 0}
mismatches = runs = 0
for i in range(args.runs):
    rng = random.Random(args.seed * 1000003 + i)
    mode = rng.choice(MODES)
    n, acts, fair, prop = model(rng)
    keep = KEEP.get(mode, lambda s, t: True)
    found, anyfair = oracle(acts, fair, prop, keep, args.bound)
    parts = conjuncts(prop)
    checked = lambda c: c[0] == "boxact" or invariant(c)
    if not anyfair:
        skipped["vacuous"] += 1
        continue
    src = source(n, acts, fair, prop)
    cfg = "SPECIFICATION Spec\nPROPERTY P\n" + CFG.get(mode, "")
    d = args.keep or tempfile.mkdtemp(prefix="fuzz-brute-")
    os.makedirs(d, exist_ok=True)
    open(d + "/F.tla", "w").write(src)
    open(d + "/F.cfg", "w").write(cfg)
    if mode == "inst": open(d + "/R.tla", "w").write(INSTANCE)
    for strict in (False, True):
        verdict, out = run(d, strict, mode)
        if verdict == "rejected":
            skipped["rejected"] += 1
            continue
        # a conjunct that is an invariant or [][A] is checked on states or steps, the rest on fair lassos
        direct = mode in KEEP or not strict
        lasso = [c for c in parts if not (direct and checked(c))]
        bad = any(
            step_violated(acts, c[1], keep) if c[0] == "boxact" else invariant_violated(acts, c, keep)
            for c in parts if direct and checked(c))
        for bound in (args.bound, args.bound + 5):
            bad = bad or any(oracle(acts, fair, c, keep, bound)[0] for c in lasso)
            if bad or verdict != "viol": break
        want = "viol" if bad else "ok"
        runs += 1
        if verdict != want:
            mismatches += 1
            print("=== seed %d run %d, %s%s: engine %s, oracle %s %s\n%s%s%s"
                  % (args.seed, i, mode, ", -strict" if strict else "", verdict,
                     want, found or "", src, cfg, "R.tla:\n" + INSTANCE if mode == "inst" else ""))
    if not args.keep: subprocess.run(["rm", "-rf", d])
print("specs", args.runs, "checks", runs, "skipped", skipped, "mismatches", mismatches)
raise SystemExit(1 if mismatches else 0)
