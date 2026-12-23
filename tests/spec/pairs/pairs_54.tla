\* error=wrong_type, expr=choose, carrier=function, place=enabled, property=never, constraint=on, action_constraint=on, replacement=constant, instance=unnamed, alias=on
---- MODULE pairs_54 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Val == ENABLED (x' = ([a1 \in {0, 1} |-> IF a1 = 0 THEN CHOOSE k \in {0, 1} : k = (IF x = 1 THEN Cardinality(x) ELSE x % 2) ELSE 0][0]))
Prop == <>(x = 7 /\ TRUE)
Con == x <= 2 /\ TRUE
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT Lim <- LimR
INVARIANT Val
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
