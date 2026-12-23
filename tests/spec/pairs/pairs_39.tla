\* error=missing_field, expr=record_except, carrier=function, place=action_constraint, property=stabilizes, fairness=strong, symmetry=on, action_constraint=on, replacement=constant, instance=unnamed, postcondition=on
---- MODULE pairs_39 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n \in {2, 3}
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == <>[](x = 0 /\ TRUE)
ACon == x' <= 2 /\ ([a1 \in {0, 1} |-> IF a1 = 0 THEN [[a |-> 0, b |-> 1] EXCEPT !.a = (IF x = 1 THEN [a |-> x].b ELSE x % 2) + @].a ELSE 0][0]) = x % 2
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- LimR
PROPERTY Prop
ACTION_CONSTRAINT ACon
POSTCONDITION Post
