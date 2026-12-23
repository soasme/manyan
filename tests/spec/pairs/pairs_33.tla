\* error=not_boolean, expr=function_except, carrier=fold, place=postcondition, property=refinement_violated, fairness=weak, symmetry=on, action_constraint=cuts, replacement=constant, instance=extends, alias=on, postcondition=on
---- MODULE pairs_33 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt, Helper
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
R == INSTANCE Abs WITH a <- x
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == R!BadSpec
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ (FoldSet(LAMBDA p1, p2 : ([[k \in 0..1 |-> k] EXCEPT ![0] = (IF 1 = 1 THEN IF 1 THEN 0 ELSE 1 ELSE 1 % 2), ![1] = @ + 1][0]) + p2, 0, {1})) >= 0
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- LimR
PROPERTY Prop
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
