---- MODULE Counter ----
EXTENDS Naturals
VARIABLE v
Start == v = 0
Grow == v' = v + 1
Behaviour == Start /\ [][Grow]_v
====
