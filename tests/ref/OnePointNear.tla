---- MODULE OnePointNear ----
\* A near miss stays unknown: `CHOOSE v : v \in S /\ P` has several values to choose
\* from, which only the choice function knows.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Pick == (CHOOSE v : v \in 0..2 /\ v >= x) < 3
Inv == Pick
====
