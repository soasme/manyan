---- MODULE dfid_initial ----
\* -dfid: an initial state violating an invariant stops TLC before it
\* reports its initial states.
\* options: -dfid 10 -workers 1
EXTENDS Naturals
VARIABLE x
Init == x \in 0..2
Next == x < 3 /\ x' = x + 1
Inv == x # 1
====
INIT Init
NEXT Next
INVARIANT Inv
