\* error=assert_false, expr=record_except, carrier=tuple, place=enabled, property=refinement_violated, fairness=strong, view=on, symmetry=on, action_constraint=cuts, replacement=scoped_constant, instance=extends
---- MODULE pairs_52 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, Helper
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
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Val == ENABLED (x' = (<<[[a |-> 0, b |-> 1] EXCEPT !.a = (IF x = 1 THEN IF Assert(x = 0, "boom") THEN 0 ELSE 1 ELSE x % 2) + @].a, 0>>[1]))
Prop == R!BadSpec
View == <<x % 2, y>>
ACon == x' # 2 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [Helper] LimR
INVARIANT Val
PROPERTY Prop
VIEW View
ACTION_CONSTRAINT ACon
