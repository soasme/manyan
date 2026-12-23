\* error=missing_field, expr=tlcget, carrier=function, place=guard, property=stabilizes, fairness=strong, view=on, constraint=on, action_constraint=cuts, replacement=calls_original, instance=extends, alias=on
---- MODULE pairs_11 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, Helper
VARIABLES x, y
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ ([a1 \in {0, 1} |-> IF a1 = 0 THEN IF TLCGet("level") >= 0 THEN (IF x = 1 THEN [a |-> x].b ELSE x % 2) ELSE 0 ELSE 0][0]) >= 0 /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Prop == <>[](x = 0 /\ TRUE)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT Ok <- Bad
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
