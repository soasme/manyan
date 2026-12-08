---- MODULE invariant_error_initial_count ----
\* An invariant fails to evaluate on the second of five initial states:
\* TLC goes on generating the initial states, counting them, as it stops.
EXTENDS Naturals
VARIABLE x
Init == x \in 1..5
Next == UNCHANGED x
Inv == x = 2 => CHOOSE b \in {} : TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
