---- MODULE theorem_name_substituted ----
\* A theorem's name is nothing to substitute for.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
ASSUME Named == TRUE
THEOREM Thm == x = 0
====
SPECIFICATION Spec
CONSTANT Thm <- Init
