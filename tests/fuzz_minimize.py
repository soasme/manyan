"""fuzz_minimize.py ENGINE SEM RUNS [OPTS...]

-minimize against brute force: on random small graphs with fairness, the
printed lasso is a fair behavior that violates a property, as manyan-sem
(SEM) also says, and no lasso of fewer states is. For the latter the
formulas are evaluated on a lasso here, with no tableau."""
import os, random, re, subprocess, sys, tempfile
import tmpdirs  # noqa: E402,F401  (#1744)


def holds(f, lasso, loop):
    """The positions of the lasso where f holds."""
    n = len(lasso)
    after = lambda i: i + 1 if i + 1 < n else loop
    op = f[0]
    if op == "in":
        return [s in f[1] for s in lasso]
    if op in ("angle", "box"):
        out = []
        for i in range(n):
            s, t = lasso[i], lasso[after(i)]
            a = (s, t) in f[1]
            out.append(a and s != t if op == "angle" else a or s == t)
        return out
    a = holds(f[1], lasso, loop)
    later = lambda i: range(min(i, loop), n)
    if op == "not":
        return [not x for x in a]
    if op == "[]":
        return [all(a[j] for j in later(i)) for i in range(n)]
    if op == "<>":
        return [any(a[j] for j in later(i)) for i in range(n)]
    b = holds(f[2], lasso, loop)
    if op == "and":
        return [x and y for x, y in zip(a, b)]
    if op == "or":
        return [x or y for x, y in zip(a, b)]
    if op == "=>":
        return [y or not x for x, y in zip(a, b)]
    assert op == "~>"
    return [all(not a[j] or any(b[k] for k in later(j)) for j in later(i)) for i in range(n)]


def model(rng):
    n = rng.randint(2, 5)
    states = range(1, n + 1)
    pairs = [(x, y) for x in states for y in states]

    def some():
        return {s for s in states if rng.random() < 0.4}

    def action():
        k = rng.randrange(6)
        if k == 0: return "s' = s", {p for p in pairs if p[1] == p[0]}
        if k == 1: return "s' # s", {p for p in pairs if p[1] != p[0]}
        if k == 2: return "s' > s", {p for p in pairs if p[1] > p[0]}
        if k == 3: return "s' < s", {p for p in pairs if p[1] < p[0]}
        if k == 4:
            m = rng.randint(1, n)
            return "s' = %d" % m, {p for p in pairs if p[1] == m}
        m = rng.randint(1, n)
        return "s = %d" % m, {p for p in pairs if p[0] == m}

    def atom():
        k = rng.randrange(3)
        if k == 0:
            v = some()
            return "(s \\in {%s})" % ", ".join(map(str, sorted(v))), ("in", v)
        text, a = action()
        if k == 1: return "<><<%s>>_s" % text, ("<>", ("angle", a))
        return "[][%s]_s" % text, ("[]", ("box", a))

    def formula(d):
        if d <= 0 or rng.random() < 0.25:
            return atom()
        k = rng.choice(["[]", "<>", "and", "or", "=>", "not", "~>", "[]<>", "<>[]"])
        t, a = formula(d - 1)
        if k == "[]": return "[](%s)" % t, ("[]", a)
        if k == "<>": return "<>(%s)" % t, ("<>", a)
        if k == "not": return "~(%s)" % t, ("not", a)
        if k == "[]<>": return "[]<>(%s)" % t, ("[]", ("<>", a))
        if k == "<>[]": return "<>[](%s)" % t, ("<>", ("[]", a))
        u, b = formula(d - 1)
        op = {"and": "/\\", "or": "\\/", "=>": "=>", "~>": "~>"}[k]
        return "((%s) %s (%s))" % (t, op, u), (k, a, b)

    succ = {x: [y for y in states if rng.random() < 0.35] for x in states}
    step = {(x, y) for x in states for y in succ[x]}
    nxt = " \\/ ".join("(s = %d /\\ s' \\in {%s})" % (x, ", ".join(map(str, succ[x])))
                       for x in states if succ[x]) or "FALSE"
    spec = "Init /\\ [][Next]_s"
    fairs = []
    for _ in range(rng.choice([0, 0, 1, 2, 3])):
        kind = rng.choice("WS")
        if rng.random() < 0.4:
            spec += " /\\ %sF_s(Next)" % kind
            fairs.append((kind, step))
        else:
            text, a = action()
            spec += " /\\ %sF_s(Next /\\ %s)" % (kind, text)
            fairs.append((kind, step & a))
    init = rng.sample(list(states), rng.randint(1, 2))
    props = [formula(rng.randint(1, 3)) for _ in range(rng.choice([1, 1, 1, 2]))]
    tla = ("---- MODULE L ----\nEXTENDS Naturals\nVARIABLE s\nInit == s \\in {%s}\nNext == %s\nSpec == %s\n%s====\n"
           % (", ".join(map(str, init)), nxt, spec,
              "".join("P%d == %s\n" % (i, p[0]) for i, p in enumerate(props))))
    cfg = "SPECIFICATION Spec\n%sCHECK_DEADLOCK FALSE\n" % "".join("PROPERTY P%d\n" % i for i in range(len(props)))
    return tla, cfg, init, succ, fairs, [p[1] for p in props]


def counterexample(lasso, loop, fairs, props):
    n = len(lasso)
    for kind, a in fairs:
        cycle = [(lasso[i], lasso[i + 1 if i + 1 < n else loop]) for i in range(loop, n)]
        if any(p in a and p[0] != p[1] for p in cycle):
            continue
        on = [any(x == s and x != y for x, y in a) for s, _ in cycle]
        if (all(on) if kind == "W" else any(on)):
            return False
    return any(not holds(p, lasso, loop)[0] for p in props)


def shortest(init, succ, fairs, props, below):
    """A counterexample of fewer states than below, or None."""
    paths = [[s] for s in init]
    for length in range(1, below):
        for path in paths:
            last = path[-1]
            for loop in range(length):
                if (loop == length - 1 or path[loop] in succ[last]) and counterexample(path, loop, fairs, props):
                    return path, loop
        paths = [p + [y] for p in paths for y in succ[p[-1]] if y != p[-1]]
        if len(paths) > 200000:
            return None
    return None


def main():
    engine, sem, runs, opts = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), int(sys.argv[3]), sys.argv[4:]   # run in scratch directories
    kinds, fails = {}, 0
    for i in range(runs):
        rng = random.Random(i)
        tla, cfg, init, succ, fairs, props = model(rng)
        d = tempfile.mkdtemp(prefix="hltl-")
        open(d + "/L.tla", "w").write(tla)
        open(d + "/L.cfg", "w").write(cfg)
        why = None
        for mode in (["-strict"], []):
            out = subprocess.run([engine, "-minimize", *mode, *opts, "L"], cwd=d, capture_output=True,
                                 text=True, timeout=300).stdout
            if "actions must be of forms" in out or "tautology" in out:
                kind = "refused" if "actions" in out else "tautology"
            elif "past its limits" in out or "a bug in Manyan" in out:
                kind = "limits"
                why = why or ("bug: " + out if "a bug" in out else None)
            elif "is violated by the initial state" in out:
                kind = "initial"
            elif re.search(r"Action property .* is violated|Invariant .* is violated", out):
                kind = "safety"   # checked during the search, as ever
            elif "Temporal propert" in out:
                kind = "violated"
                lasso = [int(x) for x in re.findall(r"^State \d+: <.*\n(?:/\\ )?s = (\d+)", out, re.M)]
                back = re.search(r"Back to state (\d+)", out)
                loop = int(back.group(1)) - 1 if back else len(lasso) - 1
                if not counterexample(lasso, loop, fairs, props):
                    why = "not a counterexample:\n" + out
                elif any(y not in succ[x] for x, y in zip(lasso, lasso[1:])) or lasso[0] not in init \
                        or back and lasso[loop] not in succ[lasso[-1]]:
                    why = "not a behavior:\n" + out
                else:
                    open(d + "/out.txt", "w").write(out)
                    t = subprocess.run([sem, "trace", "L.tla", "L.cfg", "out.txt"], cwd=d,
                                       capture_output=True, text=True, timeout=300).stdout
                    if "violated" not in t or "not a " in t or "fair no" in t:
                        why = "manyan-sem: %s\n%s" % (t, out)
                    found = why is None and shortest(init, succ, fairs, props, len(lasso))
                    if found:
                        why = "shorter: %s\n%s" % (found, out)
            else:
                kind = "holds"
                found = shortest(init, succ, fairs, props, 7)
                if found:
                    why = "holds, but: %s\n%s" % (found, out)
            kinds[kind] = kinds.get(kind, 0) + 1
            if why:
                break
        if why:
            fails += 1
            print("=== run %d (%s): %s" % (i, d, why))
            print(tla + cfg)
            if fails >= 3:
                break
        else:
            subprocess.run(["rm", "-rf", d])
    print(kinds, "failures:", fails)
    sys.exit(bool(fails))


main()
