---- MODULE refusal_temporal_tlc ----
\* refusal_temporal's refusal, in TLC's words alone.
EXTENDS Integers
VARIABLE x
P == \AA h : [](h = x)
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
PROPERTY P
