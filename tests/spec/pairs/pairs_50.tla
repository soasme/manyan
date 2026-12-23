\* error=not_enumerable, expr=function_except, carrier=tuple, place=invariant, property=leadsto_violated, fairness=strong, view=on, constraint=on, replacement=scoped_constant, instance=substitution
---- MODULE pairs_50 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Val == (<<[[k \in 0..1 |-> k] EXCEPT ![0] = (IF x = 1 THEN IF \A e2 \in Nat : e2 >= x THEN 0 ELSE 1 ELSE x % 2), ![1] = @ + 1][0], 0>>[1]) >= 0
Prop == (x = 0 /\ TRUE) ~> (x = 7)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Lim <- [HelperS] LimR
INVARIANT Val
PROPERTY Prop
VIEW View
CONSTRAINT Con
