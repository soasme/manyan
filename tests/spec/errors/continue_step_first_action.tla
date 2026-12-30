---- MODULE continue_step_first_action ----
\* options: -continue
\* Two actions take each step: a trace to a violating step into a state seen
\* already names the first of them, as TLC does (#1849).
EXTENDS Naturals
VARIABLES x
Init == x = 0
A0 == x < 3 /\ x' = x + 1
A1 == x < 3 /\ x' = x + 1
Next == A0 \/ A1
Spec == Init /\ [][Next]_x
P == [][x' = x]_x
Inv == x < 2
====
SPECIFICATION Spec
PROPERTY P
INVARIANT Inv
CHECK_DEADLOCK FALSE
