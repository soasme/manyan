---- MODULE assumption_name_postcondition ----
\* An assumption's name is no postcondition.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
ASSUME Named == TRUE
THEOREM Thm == x = 0
====
SPECIFICATION Spec
POSTCONDITION Named
