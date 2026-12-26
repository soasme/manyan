---- MODULE replaced_definition_invariant ----
\* A replaced definition is evaluated in each state, constant or not (#1072).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Cap == 1 + 0
L == FALSE
====
INIT Init
NEXT Next
CONSTANT Cap <- L
INVARIANT Cap
