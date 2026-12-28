---- MODULE property_reuses_fairness_name ----
\* As TLC, warn that a property which is all the fairness assumed cannot be violated.
EXTENDS Naturals
VARIABLE pos
Start == pos = 0
Advance == pos' = (pos + 1) % 3
Progress == WF_pos(Advance)
Walk == Start /\ [][Advance]_pos /\ Progress
====
SPECIFICATION Walk
PROPERTY Progress
