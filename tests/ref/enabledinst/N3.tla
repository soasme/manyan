---- MODULE N3 ----
\* An instance's ENABLED reads UNCHANGED x as x' = x (Specifying Systems
\* §17.8): only x' is the twin's own; x is what the instance substitutes.
VARIABLE x
A == UNCHANGED x /\ x' = 0
B == ENABLED A
====
