\* error=no_witness, expr=bags, carrier=quantifier, place=assume, property=invariant_holds, fairness=weak, view=on, constraint=cuts, action_constraint=on, replacement=calls_original, instance=extends
---- MODULE pairs_21 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, Helper
VARIABLES x, y
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Inv == x >= 0 /\ TRUE
View == <<x % 2, y>>
Con == x <= 0 /\ TRUE
ACon == x' <= 2 /\ TRUE
ASSUME (IF \E a4 \in {0, 1} : a4 = (LET v == (IF 1 = 1 THEN CHOOSE e1 \in {0, 1} : e1 > 1 ELSE 1 % 2) IN CopiesIn(v, SetToBag({v})) * v) THEN (LET v == (IF 1 = 1 THEN CHOOSE e1 \in {0, 1} : e1 > 1 ELSE 1 % 2) IN CopiesIn(v, SetToBag({v})) * v) ELSE 0) >= 0
====
SPECIFICATION Spec
CONSTANT Ok <- Bad
INVARIANT Inv
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
