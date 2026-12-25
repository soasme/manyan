---- MODULE replaced_by_true_on_right ----
\* C <- TRUE replaces C, though it is read as C = TRUE: nothing may be replaced by C.
EXTENDS Naturals
CONSTANT C, D
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
====
INIT Init
NEXT Next
CONSTANT D <- C
CONSTANT C <- TRUE
