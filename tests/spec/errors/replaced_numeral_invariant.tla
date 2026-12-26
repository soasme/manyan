---- MODULE replaced_numeral_invariant ----
\* The error shows the replacement's value (#1072).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Cap == 1
L == 3
====
INIT Init
NEXT Next
CONSTANT Cap <- L
INVARIANT Cap
