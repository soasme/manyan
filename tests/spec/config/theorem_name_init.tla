---- MODULE theorem_name_init ----
\* A theorem's name is no initial predicate.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
ASSUME Named == TRUE
THEOREM Thm == x = 0
====
INIT Thm
NEXT Next
