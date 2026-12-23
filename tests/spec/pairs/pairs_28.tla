\* error=incomparable, expr=function_except, carrier=record, place=assume, property=invariant_holds, fairness=strong, symmetry=on, constraint=cuts, action_constraint=on, replacement=scoped_calls_original, instance=unnamed
---- MODULE pairs_28 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n = 2
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Inv == x >= 0 /\ TRUE
Con == x <= 0 /\ TRUE
ACon == x' <= 2 /\ TRUE
ASSUME ([f |-> [[k \in 0..1 |-> k] EXCEPT ![0] = (IF 1 = 1 THEN IF 1 = "a" THEN 0 ELSE 1 ELSE 1 % 2), ![1] = @ + 1][0]].f) >= 0
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- [Helper] Bad
INVARIANT Inv
CONSTRAINT Con
ACTION_CONSTRAINT ACon
