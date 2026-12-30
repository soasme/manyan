"""fuzz_ltl.py ENGINE SEM [--runs N] [--seed S] [--opts=OPTS]

Random temporal properties with <><<A>>_v and [][A]_v anywhere, which TLC
rejects: the engine with -strict against manyan-sem, its verdict and, for a
violation, that manyan-sem finds its counterexample a fair behavior that
violates the property. With --opts=-simulate... only violations are
checked."""
import argparse, os, random, re, subprocess, sys, tempfile
import tmpdirs  # noqa: E402,F401  (#1744)

ap = argparse.ArgumentParser()
ap.add_argument("engine")
ap.add_argument("sem")
ap.add_argument("--runs", type=int, default=200)
ap.add_argument("--seed", type=int, default=1)
ap.add_argument("--opts", default="")
ap.add_argument("--keep", default="")
args = ap.parse_args()
args.engine, args.sem = os.path.abspath(args.engine), os.path.abspath(args.sem)   # run in scratch directories


def model(rng):
    n = rng.randint(2, 4)
    two = rng.random() < 0.4
    states = [(a, b) for a in range(1, n + 1) for b in (range(1, 3) if two else [1])]

    def pred():
        k = rng.random()
        if k < 0.7 or not two:
            return "s \\in {%s}" % ", ".join(str(m) for m in range(1, n + 1) if rng.random() < 0.4)
        return "t = %d" % rng.randint(1, 2)

    def action():
        return rng.choice([
            "s' = s", "s' # s", "s' > s", "s' < s", "s' = %d" % rng.randint(1, n),
            "s = %d /\\ s' = %d" % (rng.randint(1, n), rng.randint(1, n)),
            "s' \\in {%d, %d}" % (rng.randint(1, n), rng.randint(1, n)), "TRUE",
        ] + (["t' # t", "t' = s", "s' = s /\\ t' = 2"] if two else []))

    def sub():
        return rng.choice(["s", "<<s, t>>", "t"] if two else ["s"])

    def formula(d):
        if d <= 0 or rng.random() < 0.25:
            return rng.choice([
                "(%s)" % pred(), "<><<%s>>_%s" % (action(), sub()), "[][%s]_%s" % (action(), sub()),
                "<><<%s>>_%s" % (action(), sub()), "[][%s]_%s" % (action(), sub()),
            ])
        k = rng.randrange(8)
        if k == 0: return "[](%s)" % formula(d - 1)
        if k == 1: return "<>(%s)" % formula(d - 1)
        if k == 2: return "((%s) /\\ (%s))" % (formula(d - 1), formula(d - 1))
        if k == 3: return "((%s) \\/ (%s))" % (formula(d - 1), formula(d - 1))
        if k == 4: return "((%s) => (%s))" % (formula(d - 1), formula(d - 1))
        if k == 5: return "~(%s)" % formula(d - 1)
        if k == 6: return "((%s) ~> (%s))" % (formula(d - 1), formula(d - 1))
        return rng.choice(["[]<>(%s)", "<>[](%s)"]) % formula(d - 1)

    vars_ = "<<s, t>>" if two else "s"
    succ = {x: [y for y in states if rng.random() < 0.3] for x in states}
    pair = lambda p: "<<%d, %d>>" % p if two else str(p[0])
    nxt = " \\/ ".join(
        "(%s = %s /\\ (%s))" % (vars_, pair(x), " \\/ ".join(
            "(s' = %d%s)" % (y[0], " /\\ t' = %d" % y[1] if two else "") for y in succ[x]))
        for x in states if succ[x]) or "FALSE"
    spec = "Init /\\ [][Next]_%s" % vars_
    for _ in range(rng.choice([0, 0, 1, 2])):
        spec += " /\\ %sF_%s(%s)" % (rng.choice("WS"), vars_, rng.choice(["Next", "Next /\\ (%s)" % action()]))
    init = rng.sample(states, rng.randint(1, 2))
    ii = " \\/ ".join("(s = %d%s)" % (x[0], " /\\ t = %d" % x[1] if two else "") for x in init)
    props = {"P%d" % i: formula(rng.randint(1, 3)) for i in range(rng.choice([1, 1, 1, 2]))}
    tla = ("---- MODULE L ----\nEXTENDS Naturals\nVARIABLE %s\nInit == %s\nNext == %s\nSpec == %s\n%s====\n"
           % ("s, t" if two else "s", ii, nxt, spec, "".join("%s == %s\n" % p for p in props.items())))
    cfg = "SPECIFICATION Spec\n%sCHECK_DEADLOCK FALSE\n" % "".join("PROPERTY %s\n" % p for p in props)
    return tla, cfg, props


def run(cmd, d):
    p = subprocess.run(cmd, cwd=d, capture_output=True, text=True, timeout=120)
    return p.returncode, p.stdout + p.stderr


fails = 0
kinds = {}
for i in range(args.runs):
    rng = random.Random(args.seed * 1000003 + i)
    tla, cfg, props = model(rng)
    d = tempfile.mkdtemp(prefix="hltl-")
    open(d + "/L.tla", "w").write(tla)
    open(d + "/L.cfg", "w").write(cfg)
    try:
        sc, sout = run([args.sem, "model", "L.tla", "L.cfg"], d)
        code, out = run([args.engine, "-strict", *args.opts.split(), "L"], d)
    except subprocess.TimeoutExpired:
        kinds["timeout"] = kinds.get("timeout", 0) + 1
        continue
    verdict = dict(re.findall(r"^property (\S+) (holds|violated)", sout, re.M))
    why = None
    if len(verdict) != len(props):
        kinds["sem-unanswered"] = kinds.get("sem-unanswered", 0) + 1
        if "unknown" not in sout:
            why = "sem: " + sout[-300:]
    elif "tautology" in out:
        kinds["tautology"] = kinds.get("tautology", 0) + 1
    else:
        bad = [p for p, v in verdict.items() if v == "violated"]
        kinds["violated" if bad else "holds"] = kinds.get("violated" if bad else "holds", 0) + 1
        if "-simulate" in args.opts and code == 0:
            pass   # simulation may miss a violation
        elif bad and code not in (12, 13) or not bad and code != 0:
            why = "verdict: sem %s, engine exit %d" % (verdict, code)
        elif bad and code and "Temporal propert" in out:
            if not re.search(r"Stuttering$|^Back to state|^\d+: Back to state", out, re.M):   # finite: stutter it
                n = max(map(int, re.findall(r"^State (\d+):", out, re.M)))
                out = re.sub(r"\n\n(\d+ states generated)", "\n\nState %d: Stuttering\n\\1" % (n + 1), out)
            open(d + "/out.txt", "w").write(out)
            _, t = run([args.sem, "trace", "L.tla", "L.cfg", "out.txt"], d)
            named = re.findall(r"Temporal property (\S+) was|Action property (\S+) ", out)
            named = [a or b for a, b in named]
            if "not a " in t or "fair no" in t or not ("behavior" in t):
                why = "trace: " + t
            elif not re.search(r"^property \S+ violated", t, re.M) and "violated" not in t:
                why = "trace violates nothing: " + t
            elif any(p not in bad for p in named):
                why = "named %s, sem violated %s" % (named, bad)
    if why:
        fails += 1
        print("=== run %d (%s): %s" % (i, d, why))
        print(tla + cfg)
        if fails >= 5:
            break
    else:
        subprocess.run(["rm", "-rf", d])
print(kinds, "failures:", fails)
