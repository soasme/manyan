---- MODULE instance_level_constraint_base ----
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == x < 5 /\ x' = x + 1
====
