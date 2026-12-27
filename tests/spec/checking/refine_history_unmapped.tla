---- MODULE refine_history_unmapped ----
\* The low spec keeps only the sum and the count: no mapping gives back the
\* values seen, so the guess that they were all 1 fails.
EXTENDS Naturals, Sequences
VARIABLES sum, n
vars == <<sum, n>>
Init == sum = 0 /\ n = 0
Next == n < 3 /\ n' = n + 1 /\ \E v \in 1..2 : sum' = sum + v
Spec == Init /\ [][Next]_vars
High == INSTANCE SeenAll WITH total <- sum, seen <- [i \in 1..n |-> 1]
Refines == High!Spec
====
SPECIFICATION Spec
PROPERTY Refines
CHECK_DEADLOCK FALSE
