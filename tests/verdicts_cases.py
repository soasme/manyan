"""The specifications tests/verdicts.py runs: hand-written shapes where a check
could pass what TLC rejects, and a random generator."""
import random


def mod(name, body, ext="Integers, Sequences, FiniteSets, TLC"):
    e = f"EXTENDS {ext}\n" if ext else ""
    return f"---- MODULE {name} ----\n{e}{body}\n====\n"


SPEC = "VARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\n"
CFG = "INIT Init\nNEXT Next\n"
CASES = {}


def case(name, body, cfg=CFG, ext="Integers, Sequences, FiniteSets, TLC", more=None):
    files = {"M.tla": mod("M", body, ext), "M.cfg": cfg}
    for k, v in (more or {}).items():
        files[k + ".tla"] = v
    CASES[name] = files


# ---- definitions found through EXTENDS / INSTANCE
deep = {
    "D0": mod("D0", "VARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\n"
              "Bad == x < 2\nBadA == [][x' < 2]_x\nBadL == <>(x = 9)\nStop == x < 1\n"
              "StopA == x' < 2\nVw == x % 2\nSym == {}"),
    "D1": mod("D1", "", "D0"),
    "D2": mod("D2", "", "D1"),
}
for key, line in [("inv", "INVARIANT Bad"), ("prop-action", "PROPERTY BadA"),
                  ("prop-live", "PROPERTY BadL"), ("constraint", "CONSTRAINT Stop\nINVARIANT Bad"),
                  ("actcon", "ACTION_CONSTRAINT StopA\nINVARIANT Bad"),
                  ("view", "VIEW Vw\nINVARIANT Bad")]:
    case("deep-" + key, "", CFG + line, "D2", deep)
    case("inst-" + key, "VARIABLE x\nI == INSTANCE D2\nInit == I!Init\nNext == I!Next\nINSTANCE D2", CFG + line, "", deep)
    case("unnamed-" + key, "VARIABLE x\nINSTANCE D2", CFG + line, "", deep)


# ---- configuration
B = SPEC + "Inv == x < 9\nBad == x < 2\n"
case("deadlock-default", B)
case("deadlock-false", B, CFG + "CHECK_DEADLOCK FALSE")
case("deadlock-true-then-false", B, CFG + "CHECK_DEADLOCK TRUE\nCHECK_DEADLOCK FALSE")
case("deadlock-false-then-true", B, CFG + "CHECK_DEADLOCK FALSE\nCHECK_DEADLOCK TRUE")
case("deadlock-lower", B, CFG + "CHECK_DEADLOCK false")
case("no-init-state", "VARIABLE x\nInit == x \\in {}\nNext == x' = x\nInv == FALSE", CFG + "INVARIANT Inv")
case("init-false", "VARIABLE x\nInit == x = 0 /\\ FALSE\nNext == x' = x")
case("assume-false-noinit", "ASSUME FALSE", "")
case("constraint-kills-init", B, CFG + "CONSTRAINT No\nINVARIANT Bad\n")
case("constraint-false-init", B + "No == FALSE\n", CFG + "CONSTRAINT No\nINVARIANT Bad")
case("constraint-hides-bad-init", "VARIABLE x\nInit == x = 5\nNext == x' = x\nNo == x < 3\nInv == x < 3", CFG + "CONSTRAINT No\nINVARIANT Inv")
case("actcon-hides-prop", SPEC + "No == x' < 1\nP == [][x' = x]_x", CFG + "ACTION_CONSTRAINT No\nPROPERTY P")
for key, line in [("unknown-inv", "INVARIANT Nope"), ("unknown-prop", "PROPERTY Nope"),
                  ("unknown-con", "CONSTRAINT Nope"), ("unknown-actcon", "ACTION_CONSTRAINT Nope"),
                  ("unknown-view", "VIEW Nope"), ("unknown-sym", "SYMMETRY Nope"),
                  ("unknown-key", "INVARIANTZ Bad"), ("lower-key", "invariant Bad"),
                  ("unknown-const", "CONSTANT Nope = 1"), ("unknown-subst", "CONSTANT Nope <- Inv"),
                  ("subst-missing", "CONSTANT Inv <- Nope"), ("unknown-post", "POSTCONDITION Nope"),
                  ("unknown-alias", "ALIAS Nope"), ("dup-inv", "INVARIANT Inv\nINVARIANT Bad"),
                  ("dup-inv-rev", "INVARIANTS Bad\nINVARIANTS Inv"), ("trailing", "INVARIANT Inv extra"),
                  ("dup-constraint", "CONSTRAINT Inv\nCONSTRAINT Bad\nINVARIANT Bad"),
                  ("dup-view", "VIEW Bad\nVIEW x\nINVARIANT Inv")]:
    case("cfg-" + key, B, CFG + line)
case("cfg-dup-init", B + "I2 == x = 5\n", "INIT Init\nINIT I2\nNEXT Next\nINVARIANT Inv")
case("cfg-dup-init-rev", B + "I2 == x = 5\n", "INIT I2\nINIT Init\nNEXT Next\nINVARIANT Inv")
case("cfg-dup-next", B + "N2 == x' = 9\n", "INIT Init\nNEXT Next\nNEXT N2\nINVARIANT Inv")
case("cfg-spec-and-init", B + "Spec == x = 5 /\\ [][x' = x]_x\n", CFG + "SPECIFICATION Spec\nINVARIANT Inv")
case("cfg-dup-const", "CONSTANT N\n" + B + "A == N < 2\n", CFG + "CONSTANT N = 1\nCONSTANT N = 5\nINVARIANT A")
case("cfg-dup-const-rev", "CONSTANT N\n" + B + "A == N < 2\n", CFG + "CONSTANT N = 5\nCONSTANT N = 1\nINVARIANT A")
case("cfg-prop-constant-false", B + "P == FALSE\n", CFG + "PROPERTY P")
case("cfg-prop-state-false", B + "P == x = 9\n", CFG + "PROPERTY P")
case("cfg-prop-box-state", B + "P == [](x < 2)\n", CFG + "PROPERTY P")
case("cfg-inv-constant-false", B + "P == FALSE\n", CFG + "INVARIANT P")
case("cfg-inv-action", B + "P == x' = x\n", CFG + "INVARIANT P")
case("cfg-inv-temporal", B + "P == [](x < 9)\n", CFG + "INVARIANT P")
case("cfg-inv-nonbool", B + "P == 3\n", CFG + "INVARIANT P")
case("cfg-con-nonbool", B + "P == 3\n", CFG + "CONSTRAINT P")
case("cfg-actcon-nonbool", B + "P == 3\n", CFG + "ACTION_CONSTRAINT P")
case("cfg-inv-param", B + "P(a) == FALSE\n", CFG + "INVARIANT P")
case("cfg-recursive-inv", B + "RECURSIVE R(_)\nR(n) == n = 0 \\/ R(n-1)\nP == R(x-1)\n", CFG + "INVARIANT P")


# ---- failures reached only through INSTANCE or LET
lib = {"L": mod("L", "A(v) == Assert(v < 2, \"boom\")\nS(v) == TLCSet(1, v) /\\ TLCGet(1) < 2\n"
                "Bad(v) == <<>>[v] = 1\nDiv(v) == 1 \\div (v - v) = 1\nASSUME TRUE")}
for op in ["A", "S", "Bad", "Div"]:
    for where, inv in [("named", f"I == INSTANCE L\nP == I!{op}(x)"), ("local", f"LOCAL INSTANCE L\nP == {op}(x)"),
                       ("let", f"INSTANCE L\nP == LET q == {op}(x) IN q"),
                       ("letunused", f"INSTANCE L\nP == LET q == {op}(x) IN TRUE"),
                       ("letarg", f"INSTANCE L\nF(a) == TRUE\nP == F({op}(x))")]:
        case(f"{where}-{op}-inv", SPEC + inv, CFG + "INVARIANT P", more=lib)
    case(f"con-{op}", SPEC + f"I == INSTANCE L\nP == I!{op}(x)", CFG + "CONSTRAINT P", more=lib)
    case(f"actcon-{op}", SPEC + f"I == INSTANCE L\nP == I!{op}(x')", CFG + "ACTION_CONSTRAINT P", more=lib)
    case(f"next-{op}", f"VARIABLE x\nI == INSTANCE L\nInit == x = 0\nNext == x < 3 /\\ I!{op}(x) /\\ x' = x + 1", more=lib)
    case(f"init-{op}", f"VARIABLE x\nI == INSTANCE L\nInit == x = 3 /\\ I!{op}(x)\nNext == x' = x", more=lib)
    case(f"assume-{op}", f"I == INSTANCE L\nASSUME I!{op}(3)", "", more=lib)


# ---- empty sets, domains, partial operators
EXPRS = {
    "choose-empty": "(CHOOSE y \\in {} : TRUE) = 1", "choose-none": "(CHOOSE y \\in {1} : FALSE) = 1",
    "head-empty": "Head(<<>>) = 1", "tail-empty": "Tail(<<>>) = <<>>", "subseq-out": "SubSeq(<<1>>, 0, 1) = <<1>>",
    "subseq-empty": "SubSeq(<<1>>, 5, 3) = <<>>", "apply-empty": "[y \\in {} |-> 1][1] = 1", "index0": "<<1>>[0] = 1",
    "card-nat": "Cardinality(Nat) = 1", "isfinite": "~IsFiniteSet(Nat)", "forall-empty-bad": "\\A y \\in {} : 1 \\div 0 = 1",
    "exists-nonset": "~\\E y \\in 3 : TRUE", "forall-nonset": "\\A y \\in 3 : TRUE", "subset-nonset": "SUBSET 3 # {}",
    "union-nonset": "UNION {1, 2} # {}", "domain-int": "DOMAIN 3 = {}", "len-nonseq": "Len({}) = 0",
    "mixed-eq": "1 # \"a\"", "mixed-set": "1 \\notin {\"a\"}", "mixed-in": "{} \\notin {1}", "bool-int": "TRUE # 1",
    "rec-missing": "[a |-> 1].b = 1", "except-out": "[<<1>> EXCEPT ![5] = 2] = <<1>>", "except-field": "[[a |-> 1] EXCEPT !.b = 2] = [a |-> 1]",
    "except-at-out": "[<<1>> EXCEPT ![5] = @ + 1] = <<1>>", "range-huge": "Cardinality(1..0) = 0", "range-nonint": "{1}..2 = {}",
    "mod-neg": "1 % (0 - 1) = 0", "mod-zero": "1 % 0 = 0", "div-zero": "1 \\div 0 = 0", "pow-neg": "2^(0-1) = 0", "pow-big": "2^31 > 0",
    "add-over": "2147483647 + 1 > 0", "mul-over": "65536 * 65536 >= 0", "neg-over": "-(-2147483647 - 1) > 0",
    "seq-enum": "<<1>> \\in Seq({1})", "seq-enumerate": "\\A s \\in Seq({1}) : TRUE", "nat-enum": "\\A n \\in Nat : TRUE",
    "subset-big": "Cardinality(SUBSET (1..40)) > 0", "funset-empty": "[{} -> {}] = {<<>>}", "funset-empty-cod": "[{1} -> {}] = {}",
    "recfun-empty": "[a : {}] = {}", "tuple-empty": "{} \\X {1} = {}", "assert-false": "Assert(FALSE, \"no\")",
    "assert-nonbool": "Assert(3, \"no\")", "if-nonbool": "IF 3 THEN TRUE ELSE TRUE", "case-none": "CASE FALSE -> TRUE",
    "case-nonbool": "CASE 3 -> TRUE [] OTHER -> TRUE", "and-nonbool": "TRUE /\\ 3 = 3 /\\ 3", "or-nonbool": "3 \\/ TRUE",
    "not-nonbool": "~3 \\/ TRUE", "implies-nonbool": "FALSE => 3", "implies-nonbool2": "3 => TRUE", "equiv-nonbool": "3 <=> 3",
    "set-filter-nonbool": "{y \\in {1} : 3} # {1,2}", "string-index": "\"ab\"[1] # 1", "string-len": "Len(\"ab\") = 2",
    "string-concat": "\"a\" \\o \"b\" = \"ab\"", "concat-mixed": "<<1>> \\o \"b\" # 1", "append-nonseq": "Append({}, 1) # 1",
    "selectseq-nonbool": "SelectSeq(<<1>>, LAMBDA y : 3) = <<>>", "sortseq": "SortSeq(<<2,1>>, LAMBDA a,b : 3) # <<>>",
    "bag": "(1 :> 2) @@ (1 :> 3) = (1 :> 2)", "permutations": "Cardinality(Permutations({})) = 1",
    "randomelement": "RandomElement({}) = 1", "tlcget-unset": "TLCGet(7) = 1", "tlcget-bad": "TLCGet(\"nope\") = 1",
    "tostring": "ToString(1) = \"1\"", "printt": "PrintT(1)", "any": "Any = Any", "model-str": "\"a\" \\in STRING",
    "int-in-string": "1 \\notin STRING", "nat-neg": "(0-1) \\notin Nat", "subseteq-nat": "{1} \\subseteq Nat",
    "seq-subseteq": "{<<1>>} \\subseteq Seq(Nat)", "fun-in-funset": "<<1>> \\in [{1} -> Nat]", "choose-nat": "(CHOOSE n \\in Nat : n > 2) = 3",
    "unbounded-choose": "(CHOOSE n : n = 1) = 1", "unbounded-forall": "\\A n : n = n", "enabled-inv": "ENABLED (x' = x + 100)",
    "temporal-in-inv": "[](x = x)",
}
for k, e in EXPRS.items():
    case("inv-" + k, SPEC + f"P == {e}", CFG + "INVARIANT P")
    case("assume-" + k, f"x == 0\nASSUME {e}", "")


# ---- next-state oddities
for k, nxt in [("unassigned", "TRUE"), ("unassigned-or", "x' = x \\/ x < 9"), ("prime-nonbool", "x' = x /\\ 3"),
               ("in-nonset", "x' \\in 3"), ("in-empty", "x' \\in {}"), ("read-before", "x' > 0 /\\ x' = 1"),
               ("twice", "x' = 1 /\\ x' = 2"), ("unchanged-expr", "UNCHANGED (x + 1) /\\ x' = x"),
               ("unchanged-assign", "x' = 0 /\\ UNCHANGED x"), ("enabled-next", "ENABLED (x' = 5) /\\ x' = x")]:
    case("next-" + k, f"VARIABLE x\nInit == x = 0\nNext == {nxt}")
case("var-unassigned-init", "VARIABLES x, y\nInit == x = 0\nNext == x' = x /\\ y' = y")
case("var-unassigned-next", "VARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x' = x")
case("var-unassigned-next-con", "VARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x' = x + 1\nNo == x < 1", CFG + "CONSTRAINT No")



HAND, CASES = dict(CASES), {}

# ---- properties: refinement, fairness, shapes
V = "VARIABLE x\nvars == x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\n"
ABS = {"A": mod("A", "VARIABLE y\nInit == y = 0\nNext == y < 2 /\\ y' = y + 1\nSpec == Init /\\ [][Next]_y\n"
                "Live == <>(y = 9)\nFair == Spec /\\ WF_y(Next)\nInv == y < 2\nBox == [](y < 2)\nAct == [][y' < 2]_y\nBadInit == y = 1")}
S = "SPECIFICATION Spec\n"
base = V + "Spec == Init /\\ [][Next]_vars\nFSpec == Spec /\\ WF_vars(Next)\nAbs == INSTANCE A WITH y <- x\n"
for t in ["Abs!Spec", "Abs!Init", "Abs!Live", "Abs!Fair", "Abs!Inv", "Abs!Box", "Abs!Act", "Abs!BadInit",
          "[](Abs!Inv)", "[][Abs!Next]_x", "<>(Abs!Inv = FALSE) /\\ <>(x = 7)", "Abs!Spec /\\ TRUE", "TRUE /\\ Abs!Box",
          "\\A i \\in 1..2 : [](x < i + 1)", "\\E i \\in 1..2 : [](x < i)", "\\A i \\in {} : <>(x = 9)",
          "\\A i \\in 1..2 : <>(x = i + 7)", "LET q == x < 2 IN []q", "IF TRUE THEN [](x < 2) ELSE TRUE",
          "CASE TRUE -> [](x < 2)", "TRUE => [](x < 2)", "FALSE \\/ [](x < 2)", "~<>(x = 2)", "[]<>(x = 0)",
          "<>[](x = 0)", "(x = 0) ~> (x = 9)", "[](x = 0 => <>(x = 9))", "[](ENABLED Next)", "<>(~ENABLED (x' = x + 1))",
          "[][UNCHANGED x]_x", "[][x' = x + 2]_vars", "<><<x' = x + 2>>_x", "[]<><<Next>>_x", "WF_x(Next)", "SF_x(Next)",
          "WF_x(x' = x + 5)", "[](x < 3) /\\ x = 1", "x = 1 /\\ [](x < 9)", "Spec /\\ <>(x = 9)",
          "[](Assert(x < 2, \"b\"))", "<>(Assert(x < 2, \"b\") /\\ x = 3)", "[][Assert(x < 2, \"b\")]_x",
          "[](<<>>[x] = 1)", "<>(1 \\div 0 = 1)", "[](x \\in Nat) /\\ <>(x = 4)"]:
    for spec in ["Spec", "FSpec"]:
        case(f"prop-{spec}-{t}".replace("/", "d").replace(" ", "")[:90], base + f"P == {t}", f"SPECIFICATION {spec}\nPROPERTY P\nCHECK_DEADLOCK FALSE", more=ABS)
for t in ["Abs!Spec", "Abs!Fair", "Abs!Live", "Abs!Box", "Abs!Inv", "Abs!Act"]:
    case("direct-" + t.replace("!", "_"), base + f"R == {t}", "SPECIFICATION Spec\nPROPERTY R\nPROPERTY Abs\nCHECK_DEADLOCK FALSE", more=ABS)
    case("directcfg-" + t.replace("!", "_"), base, f"SPECIFICATION Spec\nPROPERTY {t}\nCHECK_DEADLOCK FALSE", more=ABS)
for k, sp in [("fair-exists", "Init /\\ [][Next]_x /\\ \\E i \\in {} : WF_x(Next)"),
              ("fair-forall", "Init /\\ [][Next]_x /\\ \\A i \\in {1} : WF_x(Next)"),
              ("two-box", "Init /\\ [][Next]_x /\\ [][x' < 2]_x"), ("box-state", "Init /\\ [][Next]_x /\\ [](x < 2)"),
              ("false-conj", "Init /\\ [][Next]_x /\\ FALSE"), ("two-init", "Init /\\ x = 1 /\\ [][Next]_x"),
              ("no-box", "Init /\\ WF_x(Next)"), ("live-conj", "Init /\\ [][Next]_x /\\ <>(x = 3)"),
              ("box-disj", "Init /\\ ([][Next]_x \\/ [][x' = x]_x)")]:
    for p in ["[](x < 2)", "<>(x = 3)", "[](x < 9)"]:
        case(f"spec-{k}-{p[-6:]}".replace(" ", ""), V + f"Spec == {sp}\nP == {p}", "SPECIFICATION Spec\nPROPERTY P\nCHECK_DEADLOCK FALSE")

# ---- postcondition, alias, view, overrides, symmetry
for k, body in [("false", "Q == FALSE"), ("nonbool", "Q == 3"), ("err", "Q == 1 \\div 0 = 1"), ("assert", "Q == Assert(FALSE, \"p\")"),
                ("diam", "Q == TLCGet(\"stats\").diameter = 99"), ("param", "Q(a) == FALSE"), ("state", "Q == x = 0")]:
    case("post-" + k, V + body, CFG + "POSTCONDITION Q\nCHECK_DEADLOCK FALSE", "Integers, TLC, Sequences")
    case("post-deep-" + k, "", CFG + "POSTCONDITION Q\nCHECK_DEADLOCK FALSE", "D2",
         {"D0": mod("D0", V + body, "Integers, TLC, Sequences"), "D1": mod("D1", "", "D0"), "D2": mod("D2", "", "D1")})
for k, body in [("err", "Al == [a |-> 1 \\div 0]"), ("nonrec", "Al == 3"), ("assert", "Al == [a |-> Assert(FALSE, \"al\")]")]:
    case("alias-" + k, V + body + "\nI == x < 2", CFG + "ALIAS Al\nINVARIANT I")
    case("alias-ok-" + k, V + body, CFG + "ALIAS Al\nCHECK_DEADLOCK FALSE")
    case("view-" + k, V + body, CFG + "VIEW Al\nCHECK_DEADLOCK FALSE")
OV = V + "N == 9\nLim == 1\nOp(a) == a < 9\nMyOp(a) == a < 2\nZero(a) == FALSE\nI == x < N\nJ == Op(x)\n"
for k, line in [("const-val", "CONSTANT N = 2\nINVARIANT I"), ("const-sub", "CONSTANT N <- Lim\nINVARIANT I"),
                ("op-sub", "CONSTANT Op <- MyOp\nINVARIANT J"), ("builtin-sub", "CONSTANT Nat <- Lim\nINVARIANT I"),
                ("plus-sub", "CONSTANT + <- Lim\nINVARIANT I"), ("arity", "CONSTANT Op <- Lim\nINVARIANT J"),
                ("modq", "CONSTANT Op <- [M] MyOp\nINVARIANT J"), ("modq-other", "CONSTANT Op <- [Other] MyOp\nINVARIANT J"),
                ("modq-val", "CONSTANT N = [M] 2\nINVARIANT I"), ("sub-chain", "CONSTANT N <- Lim Lim <- Op\nINVARIANT I"),
                ("set-model", "CONSTANT N = {a, b}\nINVARIANT I"), ("inv-sub", "CONSTANT I <- J\nINVARIANT I")]:
    case("over-" + k, OV, CFG + line + "\nCHECK_DEADLOCK FALSE")
LIBO = {"L": mod("L", "N == 9\nI(v) == v < N")}
for k, line in [("const", "CONSTANT N = 2"), ("modq", "CONSTANT N = [L] 2"), ("modq-sub", "CONSTANT N <- [L] Lim")]:
    for how, inst, ref in [("inst", "Q == INSTANCE L\n", "Q!I(x)"), ("unnamed", "INSTANCE L\n", "I(x)")]:
        case(f"over-{how}-{k}", V + "Lim == 1\n" + inst + f"P == {ref}", CFG + line + "\nINVARIANT P\nCHECK_DEADLOCK FALSE", more=LIBO)
    case(f"over-ext-{k}", V + "Lim == 1\nP == I(x)", CFG + line + "\nINVARIANT P\nCHECK_DEADLOCK FALSE",
         "Integers, L", LIBO)
SYM = "CONSTANT P\nVARIABLE s\nPerms == Permutations(P)\nInit == s = {}\nNext == \\E p \\in P : p \\notin s /\\ s' = s \\cup {p}\n"
for k, extra, line in [("inv", "I == Cardinality(s) < 2", "INVARIANT I"), ("live", "L == <>(s = {})", "PROPERTY L"),
                       ("pick", "I == \\A q \\in s : q = CHOOSE r \\in P : TRUE", "INVARIANT I"),
                       ("act", "A == [][s = {} ]_s", "PROPERTY A"), ("bad-sym", "Bad == 3\nI == TRUE", "INVARIANT I")]:
    case("sym-" + k, SYM + extra, CFG + f"CONSTANT P = {{a, b, c}}\nSYMMETRY {'Bad' if k == 'bad-sym' else 'Perms'}\n{line}\nCHECK_DEADLOCK FALSE")

# ---- errors inside ENABLED, action subscripts, LET/recursion, lazy values
for k, e in [("enabled-assert", "ENABLED (Assert(FALSE, \"e\") /\\ x' = x)"), ("enabled-div", "ENABLED (x' = 1 \\div 0)"),
             ("enabled-prime-nonbool", "ENABLED (x' = x /\\ 3)"), ("enabled-unassigned", "ENABLED (x' > x)"),
             ("lazy-set", "{1 \\div y : y \\in {0}} # {}"), ("lazy-fun", "[y \\in {0} |-> 1 \\div y] # <<>>"),
             ("lazy-fun-card", "DOMAIN [y \\in {0} |-> 1 \\div y] = {1}"), ("lazy-filter", "{y \\in {0} : 1 \\div y = 1} # {1}"),
             ("lazy-let", "LET f == [y \\in {0} |-> 1 \\div y] IN DOMAIN f = {0}"), ("lazy-arg", "LET F(a) == x >= 0 IN F(1 \\div 0)"),
             ("lazy-union", "0 \\in ({0} \\cup {1 \\div y : y \\in {0}})"), ("lazy-subset", "{} \\in SUBSET {1 \\div 0}"),
             ("lazy-funset", "[{} -> {1 \\div 0}] # {}"), ("lazy-rec", "[a |-> 1, b |-> 1 \\div 0].a = 1"),
             ("lazy-tuple", "<<1, 1 \\div 0>>[1] = 1"), ("lazy-len", "Len(<<1 \\div 0>>) = 1"), ("lazy-card", "Cardinality({1 \\div 0}) = 1"),
             ("lazy-or", "x >= 0 \\/ 1 \\div 0 = 1"), ("lazy-exists", "\\E y \\in {1, 0} : 1 \\div y = 1"),
             ("lazy-forall", "\\A y \\in {1, 0} : y > 5 /\\ 1 \\div y = 1"), ("choose-order", "(CHOOSE y \\in {2, 1, 3} : y > 1) = 3"),
             ("choose-set", "(CHOOSE s \\in SUBSET {1,2} : Cardinality(s) = 1) = {2}"), ("tostring-set", "ToString({3,1,2}) = \"{3, 1, 2}\""),
             ("tostring-rec", "ToString([b |-> 1, a |-> 2]) = \"[a |-> 2, b |-> 1]\""), ("tostring-fun", "ToString([y \\in {2,3} |-> y]) # \"(2 :> 2 @@ 3 :> 3)\""),
             ("seq-fun", "[y \\in 1..2 |-> y] # <<1,2>>"), ("rec-fun", "[a |-> 1] # [y \\in {\"a\"} |-> 1]"), ("empty-fun", "<<>> # [y \\in {} |-> y]"),
             ("str-set-mix", "Cardinality({1, \"a\"}) = 2"), ("set-set-mix", "{1} # {\"a\"}"), ("model-int", "Cardinality({<<>>, {}}) = 2")]:
    case("e-inv-" + k, SPEC + f"P == {e}", CFG + "INVARIANT P\nCHECK_DEADLOCK FALSE")
    case("e-con-" + k, SPEC + f"P == {e}", CFG + "CONSTRAINT P\nCHECK_DEADLOCK FALSE")
    case("e-init-" + k, "VARIABLE x\n" + f"Init == x = 0 /\\ {e}\nNext == x' = x", CFG)

assert not set(HAND) & set(CASES)
CASES.update(HAND)


def random_case(seed):
    """A liveness and refinement specification: fairness, ENABLED, INSTANCE WITH and constraints."""
    r = random.Random(seed)
    V = ["x", "y"]
    def val(): return r.choice("012")
    def term(): return r.choice([r.choice(V), val(), f"(({r.choice(V)} + 1) % 3)"])
    def atom(): return f"{r.choice(V)} {r.choice(['=', '#', '<', '>'])} {term()}"
    def state(d=0):
        k = r.randrange(6 if d < 2 else 1)
        if k == 0 or k == 5: return atom()
        if k == 1: return f"({state(d+1)} /\\ {state(d+1)})"
        if k == 2: return f"({state(d+1)} \\/ {state(d+1)})"
        if k == 3: return f"~({state(d+1)})"
        return f"(\\E v \\in 0..{val()} : {r.choice(V)} = v)"
    def assign():
        v, w = r.sample(V, 2)
        k = r.randrange(4)
        if k == 0: return f"{v}' = {term()} /\\ {w}' = {term()}"
        if k == 1: return f"{v}' = {term()} /\\ UNCHANGED {w}"
        if k == 2: return f"{v}' \\in {{{val()}, {val()}}} /\\ UNCHANGED {w}"
        return f"UNCHANGED <<x, y>>"
    acts = [f"A{i} == {state()} /\\ {assign()}" for i in range(3)]
    acts.append("P(i) == x = i /\\ x' = (i + " + val() + ") % 3 /\\ UNCHANGED y")
    names = ["A0", "A1", "A2", "P(0)", "P(1)", "Next", "(A0 \\/ A1)", "(\\E i \\in 0..2 : P(i))"]
    sub = lambda: r.choice(["vars", "vars", "x", "y", "<<y, x>>"])
    def fair():
        k = r.randrange(5)
        f = r.choice(["WF", "SF"])
        if k == 0: return f"\\A i \\in 0..2 : {f}_{sub()}(P(i))"
        if k == 1: return f"\\E i \\in 0..1 : {f}_{sub()}(P(i))"
        return f"{f}_{sub()}({r.choice(names)})"
    fairs = [fair() for _ in range(r.randrange(3))]
    abs_expr = r.choice(["x", "y", "(x + y) % 3", "IF x = 0 THEN y ELSE x", "x % 2"])
    absm = ("---- MODULE Abs ----\nEXTENDS Integers\nVARIABLE z\n"
            f"Init == z = {val()}\nStep == z' = (z + {r.choice('12')}) % 3\nSet == z = {val()} /\\ z' = {val()}\nNext == Step \\/ Set\n"
            f"Spec == Init /\\ [][Next]_z\nFair == Spec /\\ {r.choice(['WF', 'SF'])}_z({r.choice(['Next', 'Step', 'Set'])})\n"
            f"Live == {r.choice(['[]<>', '<>[]', '<>'])}(z = {val()})\nEn == []<>(ENABLED {r.choice(['Step', 'Set', '<<Next>>_z'])})\n"
            f"WFp == {r.choice(['WF', 'SF'])}_z({r.choice(['Step', 'Set'])})\n====\n")
    def prop(d=0):
        k = r.randrange(13 if d < 2 else 1)
        if k == 0: return state()
        if k == 1: return f"[]({prop(d+1)})"
        if k == 2: return f"<>({prop(d+1)})"
        if k == 3: return f"(({prop(d+1)}) ~> ({prop(d+1)}))"
        if k == 4: return f"(({prop(d+1)}) /\\ ({prop(d+1)}))"
        if k == 5: return f"(({prop(d+1)}) \\/ ({prop(d+1)}))"
        if k == 6: return f"(({prop(d+1)}) => ({prop(d+1)}))"
        if k == 7: return f"~({prop(d+1)})"
        if k == 8: return fair()
        if k == 9: return f"[]<>(ENABLED {r.choice(names)})"
        if k == 10: return f"[]<><<{r.choice(names)}>>_{sub()}"
        if k == 11: return f"[][{r.choice(names)} \\/ {state()}]_{sub()}"
        return f"(\\A v \\in 0..{val()} : <>({r.choice(V)} = v))"
    props = r.choice([["Q"], ["Q"], ["RSpec"], ["RFair"], ["RLive"], ["REn"], ["RWFp"], ["Q", "RLive"]])
    m = ("---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nvars == <<x, y>>\n"
         f"Init == x = {val()} /\\ y \\in {{{val()}, {val()}}}\n" + "\n".join(acts) +
         "\nNext == A0 \\/ A1 \\/ A2" + (" \\/ \\E i \\in 0..2 : P(i)" if r.random() < 0.6 else "") +
         f"\nSpec == Init /\\ [][Next]_vars" + "".join(f" /\\ ({f})" for f in fairs) +
         f"\nR == INSTANCE Abs WITH z <- {abs_expr}\nRSpec == R!Spec\nRFair == R!Fair\nRLive == R!Live\nREn == R!En\nRWFp == R!WFp\nQ == {prop()}\n"
         f"Con == {state()}\nACon == {r.choice(['x', 'y'])}' {r.choice(['#', '<='])} {term()}\nView == {r.choice(['<<x, y>>', 'x', '<<x, y % 2>>'])}\n====\n")
    cfg = "SPECIFICATION Spec\n" + "".join(f"PROPERTY {p}\n" for p in props) + "CHECK_DEADLOCK FALSE\n"
    if r.random() < 0.2: cfg += "CONSTRAINT Con\n"
    if r.random() < 0.15: cfg += "ACTION_CONSTRAINT ACon\n"
    if r.random() < 0.1: cfg += "VIEW View\n"
    return {"M.tla": m, "M.cfg": cfg, "Abs.tla": absm}
