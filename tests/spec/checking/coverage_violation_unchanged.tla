---- MODULE coverage_violation_unchanged ----
\* -coverage after a violation: TLC counts no conjunct of the violating step.
\* options: -coverage 1 -workers 1
EXTENDS Naturals
VARIABLE x, y
Init == x = 0 /\ y = 0
Next == x' = x + 1 /\ UNCHANGED y
Inv == x < 3
====
INIT Init
NEXT Next
INVARIANT Inv
