---- MODULE definition_replaced_by_rows ----
\* Rows for what takes no arguments, reached through a replacement, fail as
\* TLC (#1192).
EXTENDS Integers, TLC
CONSTANT C
D == 1
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == PrintT(<<x, D>>)
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Inv
CONSTANT C(1) = 2
D <- C
