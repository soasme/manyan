---- MODULE InstEnabledQuantParam ----
\* An instance with a parameter is not read: its ENABLED under a quantifier stays open (unknown), and so does not prove.
EXTENDS Naturals
VARIABLE z
J(a) == INSTANCE InstEnabledN WITH x <- a, y <- z
Init == z = 0
Next == z' = (z + 1) % 2
Spec == Init /\ [][Next]_z
Par == \E i \in {0, 1} : J(i)!E
====
