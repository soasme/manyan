---- MODULE tuple_source_initial_count ----
\* (warpspec-005) As tuple_source, of the second of five initial states:
\* TLC, which cannot fingerprint, has generated all five.
EXTENDS Naturals
VARIABLE x
Init == x \in 1..5
Next == UNCHANGED x
Inv == x = 2 => <<1>>[2] = 1
====
INIT Init
NEXT Next
INVARIANT Inv
