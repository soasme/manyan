\* error=no_case_arm, expr=lambda, carrier=compared_function, place=view, property=false_conjunct, view=on, constraint=cuts, action_constraint=on, replacement=calls_original, instance=named, alias=on
---- MODULE pairs_38 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE Helper
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Prop == [](x < 7 /\ TRUE) /\ x = 7
View == <<x % 2, y, IF ((LET S == {{[c1 \in {0} |-> (LET Apply(F(_), a) == F(a) IN Apply(LAMBDA k : k, (IF x = 1 THEN CASE x = 0 -> 0 ELSE x % 2)))]}} IN IF S = S THEN <<x % 2>> ELSE <<0>>)[1]) = x % 2 THEN 0 ELSE x>>
Con == x <= 0 /\ TRUE
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT Ok <- Bad
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
