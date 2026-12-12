---- MODULE ConstrEnabled ----
\* A constraint with ENABLED: x = 3, where A is still enabled, is not
\* searched past, so x never reaches 4 within the constraint.
EXTENDS Naturals
VARIABLE x
A == x < 5 /\ x' = x + 1
Init == x = 0
Next == A
Constr == ~ENABLED A \/ x < 3
Inv == x < 4
====
