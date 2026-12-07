---- MODULE theorem_name_constraint ----
\* A theorem's name is no constraint.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
ASSUME Named == TRUE
THEOREM Thm == x = 0
====
SPECIFICATION Spec
CONSTRAINT Thm
