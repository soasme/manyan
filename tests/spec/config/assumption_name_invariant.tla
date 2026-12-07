---- MODULE assumption_name_invariant ----
\* An assumption's name is no invariant.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
ASSUME Named == TRUE
THEOREM Thm == x = 0
====
SPECIFICATION Spec
INVARIANT Named
