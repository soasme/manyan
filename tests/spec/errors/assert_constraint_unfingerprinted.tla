---- MODULE assert_constraint_unfingerprinted ----
\* A failing Assert in a CONSTRAINT, in a function TLC computes to compare
\* it: TLC cannot fingerprint it and exits 75, not 14 (tests/pairs, after #225).
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
Lim == 2
Ok(n) == n < Lim
LimR == 1
Bad(n) == n < 2 \/ n \in {2, 3}
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Con == x <= 2 /\ ((LET S == {{[c1 \in {0} |-> (IF x = 1 THEN IF Assert(x = 0, "boom") THEN 0 ELSE 1 ELSE x % 2)]}} IN IF S = S THEN <<x % 2>> ELSE <<0>>)[1]) = x % 2
====
SPECIFICATION Spec
CONSTRAINT Con
