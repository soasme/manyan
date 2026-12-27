---- MODULE Book4 ----
\* I!B is ENABLED (z' = z /\ z' = 0), that is z = 0: it holds in the
\* initial state z = 0 and fails in z = 1.
EXTENDS Naturals
VARIABLE z
I == INSTANCE N3 WITH x <- z
Init == z = 0
Next == z' = 1 - z
Spec == Init /\ [][Next]_z
Inv == I!B <=> (z = 0)
====
