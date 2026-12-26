---- MODULE fingerprint_trace_member_record ----
\* A membership test that fails is in TLC's fingerprint stack trace (#1160).
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x \notin [a : {1}]
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
