---- MODULE replaced_numeral_postcondition ----
\* The postcondition is the replacement's value (#1072).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Cap == 1
L == TRUE
====
INIT Init
NEXT Next
CONSTANT Cap <- L
POSTCONDITION Cap
