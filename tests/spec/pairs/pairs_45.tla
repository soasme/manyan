\* error=assert_false, expr=function_except, carrier=quantifier, place=guard, property=never, view=on, constraint=on, replacement=constant, instance=named, alias=on
---- MODULE pairs_45 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE Helper
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ (IF \E a4 \in {0, 1} : a4 = [[k \in 0..1 |-> k] EXCEPT ![0] = (IF x = 1 THEN IF Assert(x = 0, "boom") THEN 0 ELSE 1 ELSE x % 2), ![1] = @ + 1][0] THEN [[k \in 0..1 |-> k] EXCEPT ![0] = (IF x = 1 THEN IF Assert(x = 0, "boom") THEN 0 ELSE 1 ELSE x % 2), ![1] = @ + 1][0] ELSE 0) = x % 2 /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Prop == <>(x = 7 /\ TRUE)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT Lim <- LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
ALIAS Alias
