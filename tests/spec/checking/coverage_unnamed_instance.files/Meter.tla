---- MODULE Meter ----
EXTENDS Naturals
VARIABLE level
Init == level = 0
Next == level < 2 /\ level' = level + 1
Spec == Init /\ [][Next]_level
====
