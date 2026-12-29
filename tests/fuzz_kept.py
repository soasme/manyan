#!/usr/bin/env python3
"""Fuzz the values the engine keeps, metamorphically.

usage: fuzz_kept.py ENGINE [--runs N] [--seed S] [--also SEEDS] [--jobs J] [--keep DIR] [--tlc "TLC CMD"]

A random model is written twice: plainly, and with some of its expressions
moved into a defined operator, a LET, a LET or top-level RECURSIVE operator,
a function definition, an operator argument, a LAMBDA, an instance's
substitution, or behind `* 1`, which SANY rates of constant level by
Naturals' a*b == TRUE. Both say the same, so the engine, by default and with
-strict, must give the same exit status and, where nothing is violated, the
same count of distinct states. A value kept from an earlier state shows as a
difference (#1125, #1157).

A run stopped early has printed what it found. With --tlc, a difference counts only where the engine differs from TLC on
the rewritten model, as TLC itself may treat a rewriting differently.
"""
import argparse, concurrent.futures, os, random, re, shlex, subprocess, sys, tempfile
import tmpdirs  # noqa: E402,F401  (#1744)

INNER = """---- MODULE Inner ----
EXTENDS Naturals
CONSTANT C
D == C
f[k \\in 1..2] == C
RECURSIVE R(_)
R(k) == IF k = 0 THEN C ELSE R(k - 1)
Fn == [k \\in 1..2 |-> C]
Ch == CHOOSE v \\in {C} : TRUE
Map == {C : k \\in 1..2}
Q(a) == \\A k \\in 1..a : C = C
L == LET v == C IN v
====
"""

# An expression is (kind, format, arguments); a bound name is ("name", n, ()).
# kind is "int" or "bool".


def name(n):
    return ("int", n, ())


class Gen:
    def __init__(self, rng):
        self.rng = rng
        self.fresh = 0

    def new(self, stem):
        self.fresh += 1
        return f"{stem}{self.fresh}"

    def leaf(self, bound, primed, level):
        choices = ["x", "y", str(self.rng.randrange(3))] + list(bound) * 2
        if primed:
            choices += ["x'", "y'"] * 2
        if level:
            choices.append('TLCGet("level")')
        return name(self.rng.choice(choices))

    def int(self, depth, bound, primed, level):
        r = self.rng
        if depth == 0 or r.random() < 0.25:
            return self.leaf(bound, primed, level)
        sub = lambda b=bound: self.int(depth - 1, b, primed, level)
        k = r.randrange(5)
        if k == 0:
            return ("int", "({0} + {1})", (sub(), sub()))
        if k == 1:
            return ("int", "({0} * {1})", (sub(), sub()))
        if k == 2:
            return ("int", "(IF {0} THEN {1} ELSE {2})",
                    (self.bool(depth - 1, bound, primed, level), sub(), sub()))
        if k == 3:
            v = self.new("c")
            return ("int", "(CHOOSE %s \\in 0..40 : %s = {0} %% 7)" % (v, v), (sub(),))
        return self.leaf(bound, primed, level)

    def bool(self, depth, bound, primed, level):
        r = self.rng
        i = lambda: self.int(max(depth - 1, 0), bound, primed, level)
        if depth == 0 or r.random() < 0.3:
            return ("bool", "({0} %s {1})" % r.choice(["<", "#", "=", "\\leq"]), (i(), i()))
        k = r.randrange(5)
        b = lambda s=bound: self.bool(depth - 1, s, primed, level)
        if k == 0:
            return ("bool", "(%s {0})" % "~", (b(),))
        if k == 1:
            return ("bool", "({0} %s {1})" % r.choice(["/\\", "\\/", "=>"]), (b(), b()))
        if k in (2, 3):
            v = self.new("q")
            q = r.choice(["\\A", "\\E"])
            return ("bool", "(%s %s \\in 1..2 : {0})" % (q, v), (b(bound + (v,)),))
        v = self.new("m")
        return ("bool", "({0} \\in {{{1} : %s \\in 1..2}})" % v, (i(), self.int(depth - 1, bound + (v,), primed, level)))


def names_in(e, bound):
    """The names of bound that e reads, in order."""
    kind, form, args = e
    if not args:
        return [form] if form in bound else []
    out = []
    for a in args:
        for n in names_in(a, bound):
            if n not in out:
                out.append(n)
    # a binder of this node binds them for its arguments only
    return out


def renamed(e, to):
    kind, form, args = e
    if not args:
        return (kind, to.get(form, form), ())
    return (kind, form, tuple(renamed(a, to) for a in args))


class Writer:
    """e as text, some of its parts rewritten; the definitions they need."""

    def __init__(self, rng, gen, rate):
        self.rng, self.gen, self.rate = rng, gen, rate
        self.defs = []
        self.inner = False

    def text(self, e, bound=(), depth=0):
        kind, form, args = e
        binder = re.match(r"\((?:CHOOSE|\\A|\\E) (\w+) ", form)
        mapped = re.search(r": (m\d+) \\in", form)
        parts = []
        for i, a in enumerate(args):
            inside = bound
            if binder:
                inside = bound + (binder.group(1),)
            elif mapped and i == 1:
                inside = bound + (mapped.group(1),)
            parts.append(self.text(a, inside, depth))
        here = form.format(*parts) if args else form
        for _ in range(2):
            if self.rng.random() >= self.rate:
                break
            here = self.wrap(kind, here, [b for b in bound if re.search(rf"\b{b}\b", here)])
        return here

    def wrap(self, kind, body, free):
        r, new = self.rng, self.gen.new
        to = {n: new("a") for n in free}

        def sub(t):
            for n, m in to.items():
                t = re.sub(rf"\b{n}\b", m, t)
            return t

        params = ", ".join(to.values())
        head = f"({params})" if free else ""
        call = f"({', '.join(free)})" if free else ""
        lets = "LET " in body
        ways = ["def", "let", "letop", "letrec", "rec", "mutual", "letfn", "id", "lambda", "choose", "hide", "inst"]
        if not free:
            ways += ["fndef", "named", "inst"]
        # what reads the next state alone is its unprimed form primed
        if re.search(r"[xy]'", body) and not re.search(r"\b[xy]\b(?!')|TLCGet|\bI\d|\b[WG]\d", body) and not re.search(r"\b[A-Z][a-z]*\d", body):
            ways += ["prime"] * 4
        way = r.choice(ways)
        if way == "prime":
            unprimed = re.sub(r"([xy])'", r"\1", body)
            n = new("v")
            if r.random() < 0.5:
                return f"(LET {n}{head} == {sub(unprimed)} IN {n}{call}')"
            self.defs.append(f"{n}{head} == {sub(unprimed)}")
            return f"{n}{call}'"
        if way == "def":
            n = new("W")
            self.defs.append(f"{n}{head} == {sub(body)}")
            return n + call
        if way == "let":
            n = new("v")
            return f"(LET {n} == {body} IN {n})"
        if way == "letop":
            n = new("w")
            return f"(LET {n}{head} == {sub(body)} IN {n}{call})"
        if way in ("letrec", "rec"):
            n, k = new("R"), new("k")
            sig = ", ".join(["_"] * (len(free) + 1))
            ps = ", ".join([k] + list(to.values()))
            define = f"{n}({ps}) == IF {k} = 0 THEN {sub(body)} ELSE {n}({', '.join([k + ' - 1'] + list(to.values()))})"
            use = f"{n}({', '.join(['1'] + free)})"
            if way == "rec":
                self.defs.append(f"RECURSIVE {n}({sig})\n{define}")
                return use
            return f"(LET RECURSIVE {n}({sig})\n {define} IN {use})"
        if way == "mutual":
            a, b, k = new("A"), new("B"), new("k")
            sig = ", ".join(["_"] * (len(free) + 1))
            ps = ", ".join([k] + list(to.values()))
            down = ", ".join([k + " - 1"] + list(to.values()))
            self.defs.append(f"RECURSIVE {a}({sig}), {b}({sig})\n"
                             f"{a}({ps}) == IF {k} = 0 THEN {sub(body)} ELSE {b}({down})\n"
                             f"{b}({ps}) == {a}({down})")
            return f"{a}({', '.join(['2'] + free)})"
        if way == "letfn":
            n, i = new("g"), new("i")
            return f"(LET {n}[{i} \\in 1..2] == {body} IN {n}[1])"
        if way == "fndef":
            n, i = new("G"), new("i")
            self.defs.append(f"{n}[{i} \\in 1..2] == {body}")
            return f"{n}[1]"
        if way == "id":
            n = new("Id")
            self.defs.append(f"{n}(v) == v")
            return f"{n}({body})"
        if way == "lambda":
            n, z = new("Ap"), new("z")
            self.defs.append(f"{n}(O(_), a) == O(a)")
            return f"{n}(LAMBDA {z} : {body}, 0)"
        if way == "named":
            t, n, z = new("T"), new("Ap"), new("z")
            self.defs.append(f"{t}({z}) == {body}")
            self.defs.append(f"{n}(O(_), a) == O(a)")
            return f"{n}({t}, 0)"
        if way == "choose":
            v = new("h")
            return f"(CHOOSE {v} \\in {{{body}}} : TRUE)"
        if way == "hide":
            return f"({body} * 1)" if kind == "int" else f"(((IF {body} THEN 1 ELSE 0) * 1) = 1)"
        # an instance, of the module's level: its substitution is out of any LET
        if lets or re.search(r"\b(LET|LAMBDA)\b", body):
            return body
        self.inner = True
        n = new("I")
        self.defs.append(f"{n}{head} == INSTANCE Inner WITH C <- {sub(body)}")
        i = n + call
        read = r.choice(["D", "f[1]", "R(1)", "Fn[2]", "Ch", "L", "Map"])
        if read == "Map":
            v = new("h")
            return f"(CHOOSE {v} \\in {i}!Map : TRUE)"
        return f"{i}!{read}"


def model(seed, rate):
    """The module, its configuration and whether it instantiates Inner, the
    same model for one seed whatever the rate of rewriting."""
    rng = random.Random(seed)
    gen = Gen(rng)
    shape = rng.choice(["inv", "inv", "con", "acon", "guard", "post", "box", "live", "enabled"])
    level = shape in ("inv", "con", "guard") and rng.random() < 0.25
    primed = shape in ("acon", "post", "box")
    slot = gen.bool(rng.randrange(1, 4), (), primed, level)
    step = gen.int(2, ("s",), False, False)
    other = gen.bool(2, ("s",), False, False)
    w = Writer(random.Random(seed + 1), gen, rate)
    p = w.text(slot)
    next_x = w.text(step, ("s",))
    guard = w.text(other, ("s",))
    act = f"\\E s \\in 1..2 : x < 3 /\\ x' = (x + s) % 4 /\\ y' = IF {guard} THEN {next_x} % 3 ELSE y"
    cfg = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n"
    spec = "Init /\\ [][Next]_<<x, y>>"
    if shape == "inv":
        top, cfg = f"P == {p}", cfg + "INVARIANT P\n"
    elif shape == "con":
        top, cfg = f"P == {p}", cfg + "CONSTRAINT P\n"
    elif shape == "acon":
        top, cfg = f"P == {p}", cfg + "ACTION_CONSTRAINT P\n"
    elif shape == "guard":
        top, act = "", f"{act} /\\ {p}"
    elif shape == "post":
        top, act = "", f"{act} /\\ {p}"
    elif shape == "box":
        top, cfg = f"P == [][{p}]_<<x, y>>", cfg + "PROPERTY P\n"
    elif shape == "live":
        spec += " /\\ WF_<<x, y>>(Next)"
        top, cfg = f"P == {rng.choice(['[]<>', '<>[]', '<>', '[]'])}({p})", cfg + "PROPERTY P\n"
    else:
        top, cfg = f"P == [](ENABLED (Next /\\ ({p})) \\/ x = 3)", cfg + "PROPERTY P\n"
    # the slot's definitions come before Next, which a guard reads
    body = "\n".join(w.defs)
    module = (f"---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLES x, y\n{body}\n"
              f"Init == x = 0 /\\ y \\in 0..1\nNext == {act}\nSpec == {spec}\n{top}\n====\n")
    return module, cfg, w.inner


def run(cmd, where):
    try:
        p = subprocess.run(cmd, cwd=where, capture_output=True, text=True, errors="replace", timeout=60)
    except subprocess.TimeoutExpired:
        return ("timeout", None)
    found = re.findall(r"(\d+) distinct states found", p.stdout)
    return (p.returncode, found[-1] if p.returncode == 0 and found else None)


def write(where, made):
    module, cfg, inner = made
    os.makedirs(where, exist_ok=True)
    for f, text in (("M.tla", module), ("M.cfg", cfg)) + ((("Inner.tla", INNER),) if inner else ()):
        with open(os.path.join(where, f), "w") as out:
            out.write(text)


def one(seed, engine, tlc, keep):
    plain, wrapped = model(seed, 0), model(seed, 0.3)
    with tempfile.TemporaryDirectory() as tmp:
        write(os.path.join(tmp, "a"), plain)
        write(os.path.join(tmp, "b"), wrapped)
        invalid, found = 0, []
        for mode in ([], ["-strict"]):
            cmd = [engine, "-workers", "1", "-noGenerateSpecTE"] + mode + ["M"]
            a, b = run(cmd, os.path.join(tmp, "a")), run(cmd, os.path.join(tmp, "b"))
            if a[0] in (150, 151) or b[0] in (150, 151):
                invalid += 1
            if a == b:
                continue
            if tlc:
                ref = run(tlc + ["-workers", "1", "-noGenerateSpecTE", "-metadir", os.path.join(tmp, "meta"), "M"],
                          os.path.join(tmp, "b"))
                if ref == b:
                    continue
                found.append(f"seed {seed} {' '.join(mode) or 'default'}: plain {a}, rewritten {b}, TLC {ref}")
            else:
                found.append(f"seed {seed} {' '.join(mode) or 'default'}: plain {a}, rewritten {b}")
        if found and keep:
            write(os.path.join(keep, f"{seed}a"), plain)
            write(os.path.join(keep, f"{seed}b"), wrapped)
    return invalid, found


def main():
    args = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    args.add_argument("engine")
    args.add_argument("--runs", type=int, default=500)
    args.add_argument("--seed", type=int, default=0)
    args.add_argument("--also", default="", help="more seeds, comma-separated: models that once differed")
    args.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    args.add_argument("--keep")
    args.add_argument("--tlc")
    o = args.parse_args()
    engine = os.path.abspath(o.engine)
    tlc = shlex.split(o.tlc) if o.tlc else None
    invalid, found = 0, []
    with concurrent.futures.ThreadPoolExecutor(o.jobs) as pool:
        seeds = list(range(o.seed, o.seed + o.runs)) + [int(s) for s in o.also.split(",") if s]
        for n, f in pool.map(lambda s: one(s, engine, tlc, o.keep), seeds):
            invalid += n
            found += f
            for line in f:
                print(line, flush=True)
    print(f"fuzz_kept: {len(seeds)} models, {len(found)} differences, {invalid} runs rejected")
    if invalid > len(seeds) // 5:
        print("fuzz_kept: too many models rejected to mean anything")
        return 1
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
