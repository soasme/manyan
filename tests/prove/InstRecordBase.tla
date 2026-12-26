---- MODULE InstRecordBase ----
\* A map of numbers raised one entry at a time, which InstRecord refines through INSTANCE.
EXTENDS Naturals
CONSTANT P
VARIABLE m
Init == m = [p \in P |-> 0]
Raise(p, b) == /\ m[p] < b
               /\ m' = [m EXCEPT ![p] = b]
Next == \E p \in P, b \in Nat : Raise(p, b)
Spec == Init /\ [][Next]_m
====
