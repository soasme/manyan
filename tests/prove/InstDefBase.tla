---- MODULE InstDefBase ----
\* A counter set to 1, which InstDef refines through INSTANCE.
VARIABLE low
Init == low = 0
Next == low' = 1
Spec == Init /\ [][Next]_low
====
