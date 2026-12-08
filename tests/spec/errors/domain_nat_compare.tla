---- MODULE domain_nat_compare ----
\* (apalache-bmc-015) The domain of a function over Nat is Nat, which TLC
\* cannot compare with {}: in an invariant of an initial state it names
\* the DOMAIN expression in the fingerprint stack trace, as compare_source.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == DOMAIN [i \in Nat |-> x] = {}
====
INIT Init
NEXT Next
INVARIANT Inv
