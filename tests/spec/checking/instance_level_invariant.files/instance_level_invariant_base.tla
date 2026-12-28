---- MODULE instance_level_invariant_base ----
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == x < 5 /\ x' = x + 1
====
