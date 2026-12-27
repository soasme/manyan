---- MODULE Sub ----
EXTENDS Naturals
VARIABLE v
CONSTANT k
Init == v = 0
Step == v' = (v + 1) % k
Spec == Init /\ [][Step]_<<v, k>>
====
