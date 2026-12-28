---- MODULE view_constraint_trace ----
\* Under a VIEW, a trace step is of the first successor with the view, its
\* action too, though a CONSTRAINT excludes it
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x < 3 /\ x' = x + 1 /\ y' = 1
B == x < 3 /\ x' = x + 1 /\ y' = 0
Next == A \/ B
Con == y = 0
V == x
Inv == x < 2
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW V
CONSTRAINT Con
INVARIANT Inv
