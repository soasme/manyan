\* error=no_case_arm, expr=let, carrier=function, place=property, property=always_eventually, fairness=strong, view=on, constraint=on, replacement=constant, instance=extends, postcondition=on
---- MODULE pairs_31 ----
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
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Prop == []<>(x >= 0 /\ ([a1 \in {0, 1} |-> IF a1 = 0 THEN LET v == (IF x = 1 THEN CASE x = 0 -> 0 ELSE x % 2) w == v IN w ELSE 0][0]) >= 0)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Lim <- LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
POSTCONDITION Post
