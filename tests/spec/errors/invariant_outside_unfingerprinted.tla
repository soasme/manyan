---- MODULE invariant_outside_unfingerprinted ----
\* An invariant failing on a state outside the CONSTRAINT, in a function TLC
\* computes to compare: TLC's replay cannot fingerprint it, and it prints the
\* invariant's fingerprint stack and exits 75 (tests/pairs, #227).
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
Val == ((LET S == {{[c1 \in {0} |-> (IF x = 1 THEN Head(SubSeq(<<0>>, 2, x)) ELSE x % 2)]}} IN IF S = S THEN <<x % 2>> ELSE <<0>>)[1]) = x % 2
Con == x <= 0 /\ TRUE
====
SPECIFICATION Spec
INVARIANT Val
CONSTRAINT Con
