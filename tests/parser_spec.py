"""Manyan against SANY on generated modules: each is read, or refused with
TLC's exit status 150, as SANY does. tests/parser/sany.txt keeps SANY's verdict
on each, and a hash of its text, so no Java is needed to run them.

    python3 tests/parser_spec.py MANYAN
    python3 tests/parser_spec.py MANYAN --bless TLA2TOOLS_JAR [--count N]

--bless asks SANY again, after a generator changes; --count N, for a longer
hunt, is N seeds a generator in place of the 60 kept."""
import concurrent.futures
import hashlib
import os
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

GOLDEN = Path(__file__).parent / "parser" / "sany.txt"

USER_IN = ["+", "-", "*", "/", "^", "<", ">", "\\leq", "\\geq", "%", "..", "\\o", "\\div", "++", "--", "**", "//", "^^", "&", "&&", "|", "||", "$", "$$", "??", "!!", "##", "%%", "|-", "|=", "-|", "=|", "::=", ":=", "<:", "=:", "(+)", "(-)", "(.)", "(/)", "(\\X)", "\\oplus", "\\ominus", "\\odot", "\\oslash", "\\otimes", "\\uplus", "\\sqcap", "\\sqcup", "\\prec", "\\preceq", "\\succ", "\\succeq", "\\sim", "\\simeq", "\\approx", "\\cong", "\\doteq", "\\propto", "\\asymp", "\\ll", "\\gg", "\\sqsubset", "\\sqsubseteq", "\\sqsupset", "\\sqsupseteq", "\\subset", "\\supset", "\\supseteq", "\\bigcirc", "\\bullet", "\\star", "\\wr", "\\cdot", "\\circ"]
BUILT_IN = ["=", "#", "/=", "/\\", "\\/", "\\land", "\\lor", "=>", "<=>", "\\equiv", "~>", "\\in", "\\notin", "\\cup", "\\union", "\\cap", "\\intersect", "\\", "\\subseteq", "\\X", "\\times"]
PRE = ["~", "\\lnot", "\\neg", "-", "DOMAIN ", "SUBSET ", "UNION ", "[]", "<>", "ENABLED "]
POST = ["^+", "^*", "^#", "'"]

def ops_module(rng, name):
    ops = rng.sample(USER_IN, rng.choice([2, 3, 4]))
    if rng.random() < .5:
        ops += rng.sample(BUILT_IN, rng.choice([1, 2]))
    post = rng.sample(POST[:3], 1) if rng.random() < .25 else []
    pre = rng.sample(["~", "-", "DOMAIN ", "SUBSET ", "UNION "], 1) if rng.random() < .35 else []
    defs = "".join(f'a {o} b == <<"{o.replace(chr(92), chr(92)*2)}", a, b>>\n' for o in ops if o in USER_IN)
    defs += "".join(f'a {p} == <<"{p}", a>>\n' for p in post)
    if "-" in pre:
        defs += '-. a == <<"neg", a>>\n'
    def atom():
        a = f'"{rng.choice("abc")}"'
        if rng.random() < .1:
            a = rng.choice([f"<<{a}>>[1]", f"[f |-> {a}].f", f"{{{a}}}", "TRUE", "FALSE", "1"])
        if post and rng.random() < .25:
            a += post[0]
        if pre and rng.random() < .25:
            a = pre[0] + a
        return a
    def expr(d=0):
        parts = [atom()]
        for _ in range(rng.choice([1, 2, 2, 3, 4])):
            r = expr(d + 1) if d < 1 and rng.random() < .15 else None
            parts += [rng.choice(ops), f"({r})" if r else atom()]
        return " ".join(parts)
    return f"---- MODULE {name} ----\nEXTENDS TLC\n{defs}E == {expr()}\nASSUME PrintT(E)\n====\n"


def junction_module(rng, name):
    def lit():
        return rng.choice(["TRUE", "FALSE", "TRUE", "FALSE", "(TRUE)", "~FALSE", "1 = 1", "2 \\in {1}"])
    def inline(d):
        e = lit() if d > 2 or rng.random() < .6 else rng.choice([
            f"IF {lit()} THEN {lit()} ELSE {lit()}", f"\\E x \\in {{1, 2}} : x = 1", f"LET y == {lit()} IN y",
            f"CASE {lit()} -> {lit()} [] OTHER -> {lit()}", f"({inline(d+1)})"])
        while rng.random() < .25:
            e += f" {rng.choice(['/' + chr(92), chr(92) + '/', chr(92) + 'land', chr(92) + 'lor', '=>', '<=>', '='])} {lit()}"
        return e
    lines = []
    def block(col, d):
        b = rng.choice(["/\\", "\\/"])
        for _ in range(rng.choice([1, 2, 2, 3])):
            c = col + (rng.choice([0] * 12 + [1, -1, 2]) if lines else 0)
            b2 = b if rng.random() < .93 else ("\\/" if b == "/\\" else "/\\")
            lead = " " * max(c, 0)
            if rng.random() < .05 and len(lead) >= 7:
                lead = lead[:-7] + "(* c *)"
            r = rng.random()
            if d < 3 and r < .22:
                lines.append(f"{lead}{b2}")
                block(c + rng.choice([2, 3, 4, 1]), d + 1)
            elif d < 3 and r < .32:
                head = rng.choice([f"{b2} \\A x \\in {{1}} :", f"{b2} IF {lit()} THEN", f"{b2} LET z == 1 IN", f"{b2} ~", f"{b2} ({lit()} =>"])
                lines.append(f"{lead}{head}")
                block(c + rng.choice([3, 5, 1, 2]), d + 1)
                if "THEN" in head:
                    lines.append(f"{' ' * max(c + 3, 0)}ELSE {inline(0)}")
                if "=>" in head:
                    lines.append(f"{' ' * max(c + 3, 0)})")
            else:
                lines.append(f"{lead}{b2} {inline(0)}")
            if rng.random() < .08:
                lines.append(" " * max(col + rng.choice([-2, 0, 1, 3]), 0) + rng.choice(["=> ", "\\land ", "\\lor ", "<=> ", "= ", "/\\ ", "\\/ "]) + lit())
    block(rng.choice([2, 4]), 0)
    return f"---- MODULE {name} ----\nEXTENDS Naturals, TLC\nE ==\n" + "\n".join(lines) + "\nASSUME PrintT(E)\n====\n"


def lexical_module(rng, name):
    bits = ['(* a *)', '(* (* b *) *)', '\\* c', '\\* (* d', '(* "*)" *)', '(* \\* e *)', '"(*"', '"*)"', '"\\*"', '"a\\"b"', '"----"', '"===="', '"\\\\"', '"\\t"', '"\\n"', '"\\q"', '(*', '*)', '"', "----", "====", "==", "====\n", "-------------", "\\\\*", "(***)", "(*)", "****", "≜", "∧", "∨", "¬", "⇒", "∈", "∀", "∃", "⟨", "⟩", "↦", "→", "≠", "≤", "≥", "∪", "∩", "⊆", "×", "÷", "∘", "⊕", "□", "◇", "~>", "↝", "⇔", "≡", "∉", "⊂", "…", "1.5", "\\b101", "\\o17", "\\hFF", "\\B11", "x_1", "_x", "1x", "WF_", "Nat", "@", "!", "::", "lbl:: ", "lbl(y):: ", ".", "..", "...", "[x \\in {1} |-> x]", "[x \\in {1} -> {2}]", "<<1>>_v", "[a: {1}]", "{x \\in {1} : TRUE}", "{x : x \\in {1}}", "CHOOSE x \\in {1} : TRUE", "LAMBDA x : x", "RECURSIVE F(_)", "LOCAL", "THEOREM", "ASSUME", "PROOF OBVIOUS", "BY DEF E", "<1>1. QED", "INSTANCE Naturals", "I!", "\\A x, y \\in {1}, z \\in {2} :", "\\A <<p, q>> \\in {<<1,2>>} : ", "EXCEPT", "![1] = @"]
    pre = ["---- MODULE %s ----" % name, "EXTENDS Naturals, TLC"]
    safe = ['(* a *)', '(* (* b *) *)', '\\* c', '"(*"', '"*)"', '"\\*"', '1', '"x"', 'TRUE', 'Nat', '{1}', '<<1>>', '(* "*)" *)', '"----"', '[x \\in {1} |-> x]']
    body = []
    for _ in range(rng.choice([1, 2, 3])):
        k = rng.choice(["def", "def", "comment", "assume", "raw"])
        a, b = (rng.choice(safe if rng.random() < .65 else bits) for _ in range(2))
        if k == "def":
            body.append(f"D{len(body)} == {a} {rng.choice(['', '=', '/' + chr(92), '+', '<<'])} {b}")
        elif k == "comment":
            body.append(f"{a} {b}")
        elif k == "assume":
            body.append(rng.choice(["ASSUME ", "THEOREM ", "AXIOM ", "LEMMA ", "COROLLARY ", "PROPOSITION ", "ASSUME N == ", "THEOREM T == ", "ASSUMPTION "]) + rng.choice(["TRUE", "1 = 1", a]) + rng.choice(["", "\nPROOF OBVIOUS", "\nOBVIOUS", " BY DEF D0", "\n<1> QED OBVIOUS", "\n<1>1. TRUE\n  OBVIOUS\n<1> QED BY <1>1"]))
        else:
            body.append(a)
    return "\n".join(pre + body + ["E == 1 + 1", "ASSUME PrintT(E)", "===="]) + "\n"


UNI = [("==", "≜"), ("/\\", "∧"), ("\\/", "∨"), ("~", "¬"), ("=>", "⇒"), ("\\in", "∈"), ("\\notin", "∉"), ("\\A", "∀"), ("\\E", "∃"), ("<<", "⟨"), (">>", "⟩"), ("|->", "↦"), ("->", "→"), ("#", "≠"), ("=<", "≤"), (">=", "≥"), ("\\cup", "∪"), ("\\cap", "∩"), ("\\subseteq", "⊆"), ("\\X", "×"), ("\\div", "÷"), ("\\o", "∘"), ("<=>", "⇔"), ("[]", "□"), ("<>", "◇")]


def unicode_module(rng, name):
    u = dict(UNI)
    def w(t, p=.6):
        return u[t] if rng.random() < p else t
    def lit():
        r = rng.random()
        if r < .5:
            return rng.choice(["TRUE", "FALSE"])
        if r < .6:
            return f"1 {w(rng.choice([chr(92) + 'in', chr(92) + 'notin']))} {{1, 2}}"
        if r < .7:
            return f"{w('<<')}1, 2{w('>>')}[1] {w(rng.choice(['#', '=<', '>=']))} 2"
        if r < .8:
            return f"{w(chr(92) + 'A')} x {w(chr(92) + 'in')} {{1}} {w(chr(92) + 'X')} {{2}} : x = x"
        if r < .9:
            return f"{w('~')} FALSE {w(rng.choice(['=>', '<=>']))} TRUE"
        return f"({{1}} {w(chr(92) + 'cup')} {{2}}) {w(chr(92) + 'subseteq')} {{1, 2}}"
    pad = lambda: rng.choice([""] * 6 + ["(* é∧ *) ", "(* 𝔸 *) ", "(* ⟨x⟩ *)", " (* 中文 *) "])
    lines = []
    def block(head, col, d):
        b = rng.choice(["/\\", "\\/"])
        for i in range(rng.choice([1, 2, 3])):
            sym = w(b, .5)
            c = col + rng.choice([0] * 10 + [1, -1, 2])
            start = head if i == 0 else " " * max(c, 0)
            if i == 0:
                col = len(start)
            if d < 2 and rng.random() < .25:
                lines.append(f"{start}{sym}")
                block(" " * (len(start) + rng.choice([1, 2, 3])), 0, d + 1)
            else:
                lines.append(f"{start}{sym} {lit()}")
    head = f"E {w('==')} {pad()}"
    if rng.random() < .5:
        lines.append(head.rstrip())
        head = " " * rng.choice([1, 2, 4]) + pad()
    block(head, 0, 0)
    return f"---- MODULE {name} ----\nEXTENDS Naturals, TLC\n" + "\n".join(lines) + "\nASSUME PrintT(E)\n====\n"


def letrec_module(rng, name):
    pool = ["F", "G", "H", "a", "b"]
    params = ["x", "y", "n", "a", "F"]
    def fresh(env, p=.06):
        free = [c for c in ["F", "G", "H", "K", "L", "a", "b", "c", "d"] if c not in env]
        if not free or rng.random() < p:
            return rng.choice(pool + params)
        return rng.choice(free)
    def expr(env, d):
        r = rng.random()
        vals = [k for k, v in env.items() if v == 0]
        if d > 2 or r < .3:
            return rng.choice(vals + ["1", "2"]) if rng.random() > .03 else rng.choice(pool)
        if r < .45:
            return f"{expr(env, d + 1)} + {expr(env, d + 1)}"
        ops = [(k, v) for k, v in env.items() if v]
        if r < .62 and ops:
            k, v = rng.choice(ops)
            if rng.random() < .05 and isinstance(v, int):
                v += rng.choice([1, -1])
            if v == "fn":
                return f"{k}[{rng.choice(['1', '2', '0'])}]"
            if v == "ho":
                return f"{k}(LAMBDA z{d} : z{d} + {expr(env, d + 1)})"
            return f"{k}({', '.join(expr(env, d + 1) for _ in range(v))})" if v else k
        return "(" + let(env, d + 1) + ")"
    def let(env, d):
        env = dict(env)
        defs = []
        for _ in range(rng.choice([1, 1, 2])):
            defs.append(definition(env, d))
        return f"LET {' '.join(defs)} IN {expr(env, d)}"
    def definition(env, d):
        k = rng.choice(["const", "const", "op", "rec", "rec", "fn", "ho", "mutual"])
        n = fresh(env)
        if k == "const":
            s = f"{n} == {expr(env, d + 1)}"
            env[n] = 0
        elif k == "op":
            ps = rng.sample([f"x{d}", f"y{d}", f"z{d}"], rng.choice([1, 2])) if rng.random() < .93 else rng.sample(["x", "y", "a"], 1)
            s = f"{n}({', '.join(ps)}) == {expr({**env, **{p: 0 for p in ps}}, d + 1)}"
            env[n] = len(ps)
        elif k == "rec":
            declare = f"RECURSIVE {n}(_) " if rng.random() < .9 else ""
            v = f"n{d}"
            arity = v if rng.random() < .97 else f"{v}, x"
            body = f"IF {v} = 0 THEN {expr({**env, v: 0}, d + 1)} ELSE {n}({v} - 1) + 1"
            s = f"{declare}{n}({arity}) == {body}"
            env[n] = 1
        elif k == "mutual":
            m = fresh({**env, n: 1})
            s = f"RECURSIVE {n}(_), {m}(_) {n}(k{d}) == IF k{d} = 0 THEN 1 ELSE {m}(k{d} - 1) {m}(j{d}) == IF j{d} = 0 THEN 2 ELSE {n}(j{d} - 1)"
            env[n] = env[m] = 1
        elif k == "fn":
            s = f"{n}[i{d} \\in 0..2] == IF i{d} = 0 THEN {expr({**env, f'i{d}': 0}, d + 1)} ELSE {n}[i{d} - 1] + 1"
            env[n] = "fn"
        else:
            s = f"{n}(G{d}(_)) == G{d}({expr(env, d + 1)})"
            env[n] = "ho"
        return s
    env, lines = {}, []
    for _ in range(rng.choice([1, 2, 3])):
        lines.append(definition(env, 0))
    lines.append(f"E == {let(env, 0)}")
    return f"---- MODULE {name} ----\nEXTENDS Naturals, TLC\n" + "\n".join(lines) + "\nASSUME PrintT(E)\n====\n"


def paths_module(rng, name):
    """A labelled expression and selectors into it, mostly ones SANY accepts."""
    labels = []
    def node(d, bound):
        r = rng.random()
        if d > 2 or r < .2:
            t = rng.choice(bound + ["1", "2", "3"])
            return t, []
        kids = lambda n, b=bound: [node(d + 1, b) for _ in range(n)]
        if r < .35:
            a, b = kids(2)
            return f"({a[0]}) {rng.choice(['+', '*'])} ({b[0]})", [("1", a), ("2", b)] + ([("<<", a), (">>", b)] if rng.random() < .4 else [])
        if r < .42:
            a, b = kids(2)
            return f"<<{a[0]}, {b[0]}>>", [("1", a), ("2", b)]
        if r < .5:
            a, b, c = kids(3)
            return f"IF ({a[0]}) = 1 THEN {b[0]} ELSE {c[0]}", [("1", a), ("2", b), ("3", c)]
        if r < .58:
            v = f"v{d}"
            body = node(d + 1, bound + [v])
            q = rng.choice(["\\A", "\\E", "CHOOSE"])
            return f"{q} {v} \\in {{1, 2}} : {body[0]}" if q != "CHOOSE" else f"CHOOSE {v} \\in {{1, 2}} : ({body[0]}) # 9", [(f"({rng.choice('12')})", body)]
        if r < .66:
            v = f"v{d}"
            body = node(d + 1, bound + [v])
            return rng.choice([(f"[{v} \\in {{1, 2}} |-> {body[0]}]", [(f"({rng.choice('12')})", body), ("1", ("{1, 2}", []))]),
                               (f"{{{body[0]} : {v} \\in {{1, 2}}}}", [(f"({rng.choice('12')})", body), ("1", ("{1, 2}", []))])])
        if r < .74:
            a, b = kids(2)
            return f"\n  /\\ ({a[0]}) = 1\n  /\\ ({b[0]}) = 2\n", [("1", a), ("2", b)]
        if r < .82:
            a = node(d + 1, bound)
            lab = f"l{len(labels)}"
            labels.append(lab)
            args = f"({', '.join(bound[1:])})" if bound[1:] else ""
            return f"({lab}{args} :: {a[0]})", [("LABEL", (lab, list(bound), a))]
        if r < .9:
            a, b = kids(2)
            return f"CASE ({a[0]}) = 1 -> {b[0]} [] OTHER -> 0", [("1", a), ("2", b)]
        a, b = kids(2)
        return f"LET q{d} == {a[0]} IN <<q{d}, {b[0]}>>", [("1", b), (":", b), (f"q{d}", a)]
    body = node(0, ["p"])
    def walk(n, depth):
        text, kids = n
        if not kids or (depth and rng.random() < .3):
            return ""
        k, child = rng.choice(kids)
        if k == "LABEL":
            lab, bound, inner = child
            args = f"({', '.join(rng.choice('12') for _ in bound[1:])})" if bound[1:] else ""
            return f"!{lab}{args}" + walk(inner, depth + 1)
        if rng.random() < .04:
            k = rng.choice(["1", "2", "3", "<<", ">>", ":", "@", "l0", "(1)"])
        return f"!{k}" + walk(child, depth + 1)
    refs = [f"D({rng.choice('12')}){walk(body, 0)}" for _ in range(rng.choice([1, 2]))]
    inst = rng.random()
    head = f"D(p) == {body[0]}"
    if inst < .15:
        head += f"\nI == INSTANCE {name}i"
        refs = [r.replace("D(", "I!D(", 1) for r in refs]
    asm = "".join(f"ASSUME PrintT({r})\n" for r in refs)
    return f"---- MODULE {name} ----\nEXTENDS Naturals, TLC\n{head}\n{asm}====\n"


def assume_module(rng, name):
    def prop():
        return rng.choice(["TRUE", "1 = 1", "TRUE", "K \\in Nat", "\\A x \\in {1, 2} : x > 0", "1 = 2", "K", "Nat", "PrintT(\"p\")", "N0", "T0", "[]TRUE", "\\A y \\in Nat : y >= 0", "ASSUME NEW x PROVE x = x", "ASSUME NEW CONSTANT S, NEW y \\in S PROVE y \\in S"])
    def proof(d=0):
        r = rng.random()
        if r < .55:
            return ""
        if r < .75:
            return rng.choice(["\nOBVIOUS", "\nPROOF OBVIOUS", "\nPROOF OMITTED", "\n  BY DEF K", "\nBY TRUE", "\n  BY T0 DEF N0"])
        steps = []
        for i in range(rng.choice([1, 2])):
            k = rng.choice([f"<1>{i + 1}. TRUE\n    OBVIOUS", "<1> SUFFICES TRUE\n    OBVIOUS", "<1> DEFINE z == 1", "<1> USE DEF K", f"<1>{i + 1}. CASE TRUE\n    OBVIOUS", "<1> HIDE DEF K", f"<1>{i + 1}. TAKE y \\in {{1}}", "<1> WITNESS 1", "<1> HAVE TRUE", f"<1>{i + 1}. PICK w \\in {{1}} : TRUE\n    OBVIOUS"])
            steps.append(k)
        return "\n" + "\n".join(steps) + "\n<1> QED OBVIOUS"
    lines = ["CONSTANT K", f"N0 == {prop()}"]
    for i in range(rng.choice([1, 2, 3])):
        kw = rng.choice(["ASSUME", "ASSUME", "ASSUMPTION", "AXIOM", "THEOREM", "LEMMA", "COROLLARY", "PROPOSITION"])
        nm = rng.choice(["", "", f"T{i} == "])
        p = prop()
        if p.startswith("ASSUME NEW") and kw in ("ASSUME", "ASSUMPTION", "AXIOM") and rng.random() < .8:
            kw = "THEOREM"
        if p == "T0" and not any("T0 ==" in l for l in lines):
            p = "N0"
        lines.append(f"{kw} {nm}{p}" + (proof() if kw not in ("ASSUME", "ASSUMPTION", "AXIOM") or rng.random() < .03 else ""))
    lines.append(rng.choice(["E == 1", "E == N0", "E == <<N0, K>>"] + ["E == T0"] * any("T0 ==" in l for l in lines)))
    lines.append("ASSUME PrintT(E)")
    return f"---- MODULE {name} ----\nEXTENDS Naturals, TLC\n" + "\n".join(lines) + "\n====\n"


def liveness_module(rng, name):
    """A small fair specification with temporal formulas, as liveness fuzzing
    makes them. Each fairness conjunct is parenthesised: a bare \\A s's body
    takes the conjuncts after it, and a second \\A s is then defined twice."""
    procs = rng.random() < .4
    if procs:
        acts = rng.sample(["x[s] = 0 /\\ x' = [x EXCEPT ![s] = 1] /\\ UNCHANGED y", "x[s] = 1 /\\ y' = 1 - y /\\ x' = x",
                           "y' = 0 /\\ x' = [x EXCEPT ![s] = 0]", "UNCHANGED vars"], 3)
        head = ["CONSTANT S"]
        init, nxt = "x = [s \\in S |-> 0] /\\ y = 0", "\\E s \\in S : A(s) \\/ B(s) \\/ C(s)"
        defs = [f"{n}(s) == {a}" for n, a in zip("ABC", acts)]
        def over(f):
            return f"\\A s \\in S : {f}" if rng.random() < .7 else f"\\E s \\in S : {f}"
        act, pred = lambda: rng.choice(["A(s)", "B(s)", "C(s)"]), lambda: rng.choice(["x[s] = 0", "x[s] # 1", "y = 1", "ENABLED A(s)"])
    else:
        acts = rng.sample(["x' = (x + 1) % 3 /\\ y' = y", "y' = 1 - y /\\ x' = x", "x > 0 /\\ x' = 0 /\\ y' = y", "x' \\in 0..2 /\\ y' = y", "UNCHANGED vars"], 3)
        head = []
        init, nxt = "x \\in 0..1 /\\ y = 0", "A \\/ B \\/ C"
        defs = [f"{n} == {a}" for n, a in zip("ABC", acts)]
        def over(f):
            return f
        act, pred = lambda: rng.choice("ABC"), lambda: rng.choice(["x = 0", "x > 1", "y = 1", "ENABLED A", "ENABLED <<B>>_vars"])
    fairs = [over(f"{rng.choice(['WF', 'SF'])}_vars({act()})") for _ in range(rng.choice([0, 1, 2, 3]))]
    prop = over(rng.choice([f"[]<>({pred()})", f"<>[]({pred()})", f"({pred()}) ~> ({pred()})", f"[]<><<{act()}>>_vars", f"<>[][~{act()}]_vars",
                            f"[]({pred()} => <>({pred()}))", f"[]<>({pred()}) => []<>({pred()})"]))
    return "\n".join([f"---- MODULE {name} ----", "EXTENDS Naturals, TLC", *head, "VARIABLES x, y", "vars == <<x, y>>", f"Init == {init}", *defs,
                      f"Next == {nxt}", "Spec == Init /\\ [][Next]_vars" + "".join(f" /\\ ({f})" for f in fairs), f"P == {prop}", "====", ""])


GENERATORS = {"ops": ops_module, "junction": junction_module, "lexical": lexical_module, "unicode": unicode_module,
              "letrec": letrec_module, "paths": paths_module, "assume": assume_module, "liveness": liveness_module}
CONFIGS = {"assume": "CONSTANT K = 1\n", "liveness": "SPECIFICATION Spec\nPROPERTY P\n"}
# Seeds beyond the sample that found a bug: \land after a bullet list (#1239).
FOUND = {"junction": [1606, 2401]}


def write(d, kind, seed):
    """Writes the module, its configuration and what it instantiates; the hash
    of its text."""
    name = f"{kind}{seed}"
    text = GENERATORS[kind](random.Random(seed), name)
    Path(d, name + ".tla").write_text(text, encoding="utf-8")
    config = CONFIGS.get(kind, "")
    if kind == "liveness" and "CONSTANT S\n" in text:
        config += "CONSTANT S = {a, b}\n"
    Path(d, name + ".cfg").write_text(config)
    if kind == "paths":   # instantiated by some: the definition without what refers to it
        body = text.replace(f"MODULE {name} ", f"MODULE {name}i ").split("\nI == ")[0].split("\nASSUME")[0]
        Path(d, name + "i.tla").write_text(body + "\n====\n", encoding="utf-8")
    return hashlib.sha256(text.encode()).hexdigest()[:12]


def sany(d, jar, names):
    """{name: "accept" or "reject"}. A JVM reads modules until one it cannot,
    so another takes the rest."""
    bad = re.compile(r"\*\*\* Errors|Fatal errors|Parse Error|Semantic errors|Lexical error|Exception")
    said = {}
    while len(said) < len(names):
        rest = names[len(said):]
        p = subprocess.run(["java", "-cp", jar, "tla2sany.SANY", *[n + ".tla" for n in rest]], cwd=d,
                           capture_output=True, encoding="utf-8", errors="replace")
        reports = (p.stdout + p.stderr).split("****** SANY2")[1:]
        if not reports:
            sys.exit(f"parser_spec.py: SANY reported nothing on {rest[0]}:\n{p.stderr[-2000:]}")
        said.update((n, "reject" if bad.search(r) else "accept") for n, r in zip(rest, reports))
    return said


def main():
    manyan = os.path.abspath(sys.argv[1])
    jar = os.path.abspath(sys.argv[sys.argv.index("--bless") + 1]) if "--bless" in sys.argv else None
    count = int(sys.argv[sys.argv.index("--count") + 1]) if "--count" in sys.argv else 60
    with tempfile.TemporaryDirectory() as d:
        if jar:
            cases = {f"{kind}{seed}": write(d, kind, seed) for kind in GENERATORS for seed in [*range(count), *FOUND.get(kind, [])]}
            said = sany(d, jar, list(cases))
            GOLDEN.parent.mkdir(exist_ok=True)
            GOLDEN.write_text("".join(f"{n} {said[n]} {cases[n]}\n" for n in cases))
        golden = [line.split() for line in GOLDEN.read_text().splitlines()]

        def check(case):
            name, verdict, digest = case
            kind = name.rstrip("0123456789")
            if write(d, kind, int(name[len(kind):])) != digest:
                return f"{name}: the generator no longer makes what SANY judged: --bless again"
            p = subprocess.run([manyan, "-deadlock", "-workers", "1", "-metadir", f"states-{name}", name], cwd=d,
                               capture_output=True, encoding="utf-8", errors="replace", timeout=60)
            if p.returncode < 0 or (p.returncode == 150) != (verdict == "reject"):
                text = Path(d, name + ".tla").read_text(encoding="utf-8")
                return f"{name}: SANY says {verdict}, manyan exits {p.returncode}\n{text}{p.stdout[-1000:]}{p.stderr[-1000:]}"
            return None

        with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as ex:
            failed = [f for f in ex.map(check, golden) if f]
    for f in failed:
        print("FAIL", f)
    print(f"total: {len(golden) - len(failed)}/{len(golden)} modules read or refused as SANY does")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
