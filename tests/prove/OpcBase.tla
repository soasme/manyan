---- MODULE OpcBase ----
EXTENDS Naturals, TLAPS
CONSTANT XInit(_)
VARIABLE p, x
Init == p = 0 /\ XInit(x)
Next == p' = (p + 1) % 2 /\ UNCHANGED x
Spec == Init /\ [][Next]_<<p, x>>
Inv == p \in {0, 1}
vBar == p
A == INSTANCE OpcAlt WITH v <- vBar
====
