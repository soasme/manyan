---- MODULE fingerprint_trace_non_set_init ----
\* A set of a part that is no set fails through its source (#1160).
EXTENDS Integers, TLC
VARIABLE x
Init == x = [2 -> {1}]
Next == UNCHANGED x
Inv == TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
