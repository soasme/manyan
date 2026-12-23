\* error=incomparable, expr=lambda, carrier=fold, place=invariant, property=invariant_holds, fairness=weak, view=on, symmetry=on, action_constraint=cuts, replacement=scoped_constant, instance=extends, alias=on, postcondition=on
---- MODULE pairs_08 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt, Helper
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Inv == x >= 0 /\ TRUE
Val == (FoldSet(LAMBDA p1, p2 : ((LET Apply(F(_), a) == F(a) IN Apply(LAMBDA k : k, (IF x = 1 THEN IF x = "a" THEN 0 ELSE 1 ELSE x % 2)))) + p2, 0, {x})) >= 0
View == <<x % 2, y>>
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [Helper] LimR
INVARIANT Inv
INVARIANT Val
VIEW View
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
