---- MODULE continue_after_invariant_error ----
\* With -continue, the violations of the successors after one an invariant
\* fails to evaluate on are reported, as TLC (#1258).
\* options: -continue
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == \E k \in {1, 2, 3, 4} : x = 0 /\ x' = k
Inv == IF x = 2 THEN 1 \div 0 = 1 ELSE x = 0
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Inv
