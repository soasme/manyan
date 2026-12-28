---- MODULE coverage_violation_trace ----
\* -coverage after a violation: the trace counts too, the violating step not whole.
\* options: -coverage 1 -workers 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1 \/ x' = x + 2
Inv == x < 5
====
INIT Init
NEXT Next
INVARIANT Inv
