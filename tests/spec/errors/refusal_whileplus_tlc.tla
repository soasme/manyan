---- MODULE refusal_whileplus_tlc ----
\* As TLC without -strict. With it: refusal_whileplus.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == <>(x = 1) -+-> <>(x = 2)
====
INIT Init
NEXT Next
PROPERTY P
