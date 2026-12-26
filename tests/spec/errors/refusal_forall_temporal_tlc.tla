---- MODULE refusal_forall_temporal_tlc ----
\* As TLC without -strict. With it: refusal_forall_temporal.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == \AA y : <>(y = x)
====
INIT Init
NEXT Next
PROPERTY P
