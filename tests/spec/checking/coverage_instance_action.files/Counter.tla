---- MODULE Counter ----
EXTENDS Naturals
VARIABLE v
Grow == v < 3 /\ v' = v + 1
Same == v' = v
====
