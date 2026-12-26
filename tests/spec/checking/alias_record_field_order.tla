---- MODULE alias_record_field_order ----
\* As TLC, the records an ALIAS builds print their fields as written, and
\* those a state holds in their order. (#862)
EXTENDS Naturals, TLC
VARIABLES n, r, f
ASSUME PrintT([nib |-> 1, tip |-> 2])
I == n = 0 /\ r = [tip |-> TRUE, nib |-> <<[tip |-> 1, nib |-> 2]>>] /\ f = [x \in {"tip", "nib"} |-> x]
N == n' = n + 1 /\ UNCHANGED <<r, f>>
P == n < 1
Al == [v |-> r, w |-> <<r, f>>, x |-> [tip |-> r.nib, nib |-> n]]
====
INIT I
NEXT N
INVARIANT P
ALIAS Al
