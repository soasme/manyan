---- MODULE constant_replaced_by_rows ----
\* Rows for what takes no arguments, reached through a replacement, fail as
\* TLC (#1192).
EXTENDS Integers, TLC
CONSTANT C, E
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == PrintT(<<x, E>>)
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Inv
CONSTANT C(1) = 2
E <- C
