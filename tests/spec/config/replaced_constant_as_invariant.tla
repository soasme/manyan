---- MODULE replaced_constant_as_invariant ----
\* A constant replaced by an operator and named: as TLC, a definition of that body.
EXTENDS Naturals
CONSTANT C, D
R == 2 > 1
E == 1 = 2
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
====
INIT Init
NEXT Next
CONSTANT C <- R
CONSTANT D <- E
INVARIANT C
CONSTRAINT C
PROPERTY C
INVARIANT D
