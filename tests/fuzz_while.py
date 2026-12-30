"""fuzz_while.py ENGINE RUNS [OPTS...]

F -+-> G of random safety F and G on random graphs, with -strict: the
engine's verdict against a direct reading of Specifying Systems 10.7, and a
printed counterexample's states against it too. With fairness, of a
subaction of Next's, so every prefix has a fair continuation and the verdict
is the same."""
import os, random, re, shutil, subprocess, sys, tempfile
import tmpdirs  # noqa: E402,F401  (#1744)
E = os.path.abspath(sys.argv[1])   # run in a scratch directory
def side(rng, n):
    # (init set or None, inv set or None, action relation or None)
    some = lambda: {m for m in range(n) if rng.random() < 0.6}
    I = some() if rng.random() < 0.6 else None
    V = some() if rng.random() < 0.4 else None
    A = {(a, b) for a in range(n) for b in range(n) if rng.random() < 0.6} if rng.random() < 0.6 else None
    parts = []
    st = lambda S: "x \\in {%s}" % ", ".join(map(str, sorted(S)))
    if I is not None: parts.append("(%s)" % st(I))
    if V is not None: parts.append("[](%s)" % st(V))
    if A is not None: parts.append("[][<<x, x'>> \\in {%s}]_x" % ", ".join("<<%d, %d>>" % p for p in sorted(A)))
    return (I, V, A), " /\\ ".join(parts) or "TRUE"
bad = 0; kinds = {}
for i in range(int(sys.argv[2])):
    rng = random.Random(i)
    n = rng.randint(2, 4)
    succ = {a: [b for b in range(n) if rng.random() < 0.4] for a in range(n)}
    init = rng.sample(range(n), rng.randint(1, 2))
    F, fs = side(rng, n); G, gs = side(rng, n)
    ok = lambda S, s: S is None or s in S
    step = lambda A, s, t: A is None or s == t or (s, t) in A
    # reachable states
    reach, todo = set(init), list(init)
    while todo:
        s = todo.pop()
        for t in succ[s]:
            if t not in reach: reach.add(t); todo.append(t)
    holds0 = lambda S, s: ok(S[0], s) and ok(S[1], s)
    fsat = any(holds0(F, s) for s in range(n))
    violated = fsat and any(not holds0(G, s) for s in init)
    seen = {s for s in init if holds0(F, s)}; todo = list(seen)
    while todo:
        s = todo.pop()
        for t in succ[s] + [s]:
            if not (step(G[2], s, t) and ok(G[1], t)): violated = True
            if step(F[2], s, t) and ok(F[1], t) and t not in seen: seen.add(t); todo.append(t)
    fair = rng.choice(["", "", " /\\ WF_x(Next)", " /\\ SF_x(Next /\\ x' > x)", " /\\ WF_x(Next /\\ x' # x)"])
    d = tempfile.mkdtemp()
    nxt = " \\/ ".join("(x = %d /\\ x' \\in {%s})" % (a, ", ".join(map(str, succ[a]))) for a in range(n))
    open(d + "/L.tla", "w").write("---- MODULE L ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in {%s}\nNext == %s\nSpec == Init /\\ [][Next]_x%s\nF == %s\nG == %s\nP == F -+-> G\n====\n" % (", ".join(map(str, init)), nxt, fair, fs, gs))
    open(d + "/L.cfg", "w").write("SPECIFICATION Spec\nPROPERTY P\nCHECK_DEADLOCK FALSE\n")
    p = subprocess.run([E, "-strict", *sys.argv[3:], "L"], cwd=d, capture_output=True, text=True, timeout=60)
    if "so whether F is satisfiable" in p.stdout:
        kinds["unknown"] = kinds.get("unknown", 0) + 1
        assert not any(holds0(F, s) for s in reach)
    else:
        kinds[violated] = kinds.get(violated, 0) + 1
        if "tautology" not in p.stdout and (p.returncode in (12, 13)) != violated or p.returncode not in (0, 12, 13, 77):
            bad += 1; print("FAIL", i, d, violated, p.returncode, open(d + "/L.tla").read(), p.stdout[-600:])
            if bad > 3: break
            continue
        if violated and p.returncode in (12, 13):   # the printed behavior has a prefix that breaks G
            tr = [int(v) for v in re.findall(r"^x = (\d+)$", p.stdout, re.M)]
            if "Back to state" in p.stdout:
                back = int(re.search(r"Back to state (\d+)", p.stdout).group(1))
                tr.append(tr[back - 1])
            ok_run = tr and tr[0] in init and all(b == a or b in succ[a] for a, b in zip(tr, tr[1:]))
            broke, held = not holds0(G, tr[0]), holds0(F, tr[0])
            for a, b in zip(tr, tr[1:]):
                if held and not (step(G[2], a, b) and ok(G[1], b)): broke = True
                held = held and step(F[2], a, b) and ok(F[1], b)
            if tr and held and not (step(G[2], tr[-1], tr[-1]) and ok(G[1], tr[-1])): broke = True
            if not (ok_run and broke):
                bad += 1; print("BAD TRACE", i, d, tr, p.stdout[-600:]); continue
    shutil.rmtree(d)
print(kinds, "failures", bad)
