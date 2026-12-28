---- MODULE OpcAlt ----
EXTENDS Naturals
VARIABLE v, x
CONSTANT XInit(_)
Init == v = 0 /\ XInit(x)
Next == v' = (v + 1) % 2 /\ UNCHANGED x
Spec == Init /\ [][Next]_<<v, x>>
====
