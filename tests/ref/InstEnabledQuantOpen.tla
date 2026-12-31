---- MODULE InstEnabledQuantOpen ----
\* Where manyan-sem cannot answer, nothing is claimed: an instance's ENABLED under a quantifier over a set it does not
\* enumerate stays open (unknown), and so does not prove.
EXTENDS Naturals
VARIABLE z
I == INSTANCE InstEnabledN WITH x <- z, y <- z
Init == z = 0
Next == z' = (z + 1) % 2
Spec == Init /\ [][Next]_z
Inf == \E i \in Nat : I!E
====
