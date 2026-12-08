---- MODULE enabled_in_init ----
\* ENABLED of an action without primes, in the initial predicate, needs
\* no next state (tlx-002).
VARIABLE x
Init == x \in IF ENABLED FALSE THEN {TRUE} ELSE {ENABLED FALSE}
Next == UNCHANGED x
Inv == x = FALSE
====
INIT Init
NEXT Next
INVARIANT Inv
