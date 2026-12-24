---- MODULE mutex ----
EXTENDS Integers
CONSTANT Processes
VARIABLES locked, critical
Init == locked = FALSE /\ critical = {}
Enter(p) == ~locked /\ locked' = TRUE /\ critical' = {q \in Processes : q = p \/ q \in critical}
Leave(p) == p \in critical /\ locked' = FALSE /\ critical' = {q \in critical : q /= p}
Next == \E p \in Processes : Enter(p) \/ Leave(p)
MutualExclusion == \A p \in critical : \A q \in critical : p = q
====
