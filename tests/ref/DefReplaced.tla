---- MODULE DefReplaced ----
EXTENDS Naturals
VARIABLE x
Step == 1
Two == 2
Big == 3
Init == x = 0
Next == x' = IF x < 6 THEN x + Step ELSE x
Inv == x % 2 = 0 /\ x <= Big + 2
====
