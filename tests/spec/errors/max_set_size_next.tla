---- MODULE max_set_size_next ----
\* A set past -maxSetSize built in the next-state relation is an
\* exception TLC did not expect, as Java throws it.
\* options: -maxSetSize 100
EXTENDS Naturals
VARIABLE x
Init == x = {}
Next == x = {} /\ x' = {n * 2 : n \in 1..101}
====
INIT Init
NEXT Next
