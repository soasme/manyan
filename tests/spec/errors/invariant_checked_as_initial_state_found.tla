---- MODULE invariant_checked_as_initial_state_found ----
\* An invariant is checked as each initial state is found.
EXTENDS Integers
VARIABLE dial
Init == dial \in {10, 20, 30} /\ (600 \div (30 - dial)) > 0
Next == UNCHANGED dial
Allowed == dial # 20
====
INIT Init
NEXT Next
INVARIANT Allowed
