---- MODULE lazy_except_enabled ----
\* tlaplus#1515: an EXCEPT on a lazy function, applied under ENABLED.
EXTENDS Naturals
VARIABLE pc
F == [[i \in Nat |-> FALSE] EXCEPT ![2] = TRUE]
Init == pc = 0
Next == UNCHANGED pc
Inv == ~ENABLED (F[2] /\ pc' = 1)
====
INIT Init
NEXT Next
INVARIANT Inv
