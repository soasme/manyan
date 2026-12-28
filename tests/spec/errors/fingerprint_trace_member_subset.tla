---- MODULE fingerprint_trace_member_subset ----
\* A membership test that fails is in TLC's fingerprint stack trace (#1160).
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x \notin SUBSET {1}
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
