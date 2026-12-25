\* error=missing_field, expr=bags, carrier=tuple, place=postcondition, property=deadlock, fairness=weak, replacement=constant, instance=substitution, postcondition=on
---- MODULE pairs_52 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Post == TLCGet("stats").distinct > 0 /\ (<<(LET v == (IF 1 = 1 THEN [a |-> 1].b ELSE 1 % 2) IN CopiesIn(v, SetToBag({v})) * v), 0>>[1]) = 1 % 2
====
SPECIFICATION Spec
CONSTANT Lim <- LimR
POSTCONDITION Post
