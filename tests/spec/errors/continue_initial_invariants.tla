---- MODULE continue_initial_invariants ----
\* Going on, TLC reports each invariant an initial state violates; of a
\* successor, only the first.
\* options: -continue
EXTENDS Naturals
VARIABLE s
Init == s = 1
Next == s < 3 /\ s' = s + 1
Inv1 == s > 1
Inv2 == s # 1 /\ s # 2
====
INIT Init
NEXT Next
INVARIANT Inv1
INVARIANT Inv2
CHECK_DEADLOCK FALSE
