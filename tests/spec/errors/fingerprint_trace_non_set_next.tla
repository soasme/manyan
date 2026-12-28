---- MODULE fingerprint_trace_non_set_next ----
\* A set of a part that is no set fails through its source (#1160).
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' \in (2 \X {})
Inv == TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
