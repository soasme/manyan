---- MODULE dfid_invariant_error ----
\* -dfid: an error evaluating an invariant names it, with the trace to the
\* state; the step to it is generated again, as TLC reports where.
\* options: -dfid 10 -deadlock -workers 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 4 /\ x' = x + 1
Inv == IF x = 2 THEN 1 \div 0 = 1 ELSE TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
