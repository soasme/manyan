---- MODULE coverage_workers_violation ----
\* An invariant violated in a level -workers expand, at its last state:
\* -coverage's report counts what the workers did of the level (#1469).
\* options: -coverage 1 -workers 4
\* oracle options: -coverage 1
EXTENDS Naturals
VARIABLES x, d
Init == x = 1 /\ d = 0
Next == d < 14 /\ d' = d + 1 /\ (x' = 2 * x \/ x' = 2 * x + 1)
Inv == x # 16383
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
