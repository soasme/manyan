---- MODULE theorem_name_substitute ----
\* A theorem's name is nothing to substitute.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
ASSUME Named == TRUE
THEOREM Thm == x = 0
====
SPECIFICATION Spec
CONSTANT Init <- Thm
