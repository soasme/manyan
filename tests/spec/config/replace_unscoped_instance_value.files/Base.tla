---- MODULE Base ----
EXTENDS Naturals
VARIABLE x
Flag == x < 2
Init == x = 0
Next == x < 3 /\ x' = x + 1
====
