---- MODULE refusal_hidden_tlc ----
\* As TLC without -strict. With it: refusal_hidden.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == \EE y : [](y = x) /\ <>(y = 1)
====
INIT Init
NEXT Next
PROPERTY P
