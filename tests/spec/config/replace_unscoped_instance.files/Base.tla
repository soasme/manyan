---- MODULE Base ----
EXTENDS Naturals
VARIABLE x
Ok(n) == n < 2
Init == x = 0
Next == Ok(x) /\ x' = x + 1
====
