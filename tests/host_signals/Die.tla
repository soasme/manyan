---- MODULE Die ----
EXTENDS Naturals
VARIABLE x, y
Init == x \in 1..3000 /\ y = 0
Next == y < 1 /\ y' = 1 /\ IF x > 32 THEN x' = 0 ELSE x = 1 /\ x' = 1 \div 0
====
