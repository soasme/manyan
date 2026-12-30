---- MODULE lower_filter_inv ----
\* x's layout is the base of TypeOK's filter, [1..2 -> 1..3]: a value
\* packed may not pass the filter, so TypeOK is still checked, and its
\* violation at x[1] = 3 found (specs/layout-infer).
EXTENDS Naturals
VARIABLE x
Init == x = [i \in 1 .. 2 |-> 1]
Next == x[1] < 3 /\ x' = [x EXCEPT ![1] = @ + 1]
TypeOK == x \in {f \in [1 .. 2 -> 1 .. 3] : f[1] < 3}
====

INIT Init
NEXT Next
INVARIANT TypeOK
