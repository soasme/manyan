---- MODULE InstEnabledQuantFalse ----
\* The violated twin of InstEnabledQuant: under a bounded quantifier an instance's ENABLED is TRUE, so its negation
\* is FALSE for every member, and the counterexamples are proved too.
EXTENDS Naturals
VARIABLE z
I == INSTANCE InstEnabledN WITH x <- z, y <- z
Init == z = 0
Next == z' = (z + 1) % 2
Spec == Init /\ [][Next]_z
Never == \E i \in {0, 1} : ~I!E
Dia == <>(\E i \in {0, 1} : ~I!E)
====
