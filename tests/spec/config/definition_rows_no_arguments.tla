---- MODULE definition_rows_no_arguments ----
\* Rows for what takes no arguments fail as it is used, as TLC (#1192).
EXTENDS Integers, TLC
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
CONSTANT D(1) = 2
