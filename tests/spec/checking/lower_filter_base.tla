---- MODULE lower_filter_base ----
\* x's layout is TypeOK's filter's base, 0 .. 9: 3, which the filter
\* rejects, packs, and the invariant, checked on its value, is violated.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 10
TypeOK == x \in {i \in 0 .. 9 : i < 3}
====

INIT Init
NEXT Next
INVARIANT TypeOK
