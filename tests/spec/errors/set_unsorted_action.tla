---- MODULE set_unsorted_action ----
\* x \in {0, "a"} is TRUE where x is 0, and an error where it is 1: TLC
\* compares 1 with "a" for equality.
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == x' = 1 /\ PrintT(x \in {0, "a"})
====
INIT Init
NEXT Next
