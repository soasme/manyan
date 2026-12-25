---- MODULE cut_later_state_error_tlc ----
\* TLC tests each successor of the initial state before it reports the finite
\* counterexample there, and no arm of the CASE is true in x = 1.
\* (soasme/manyan#248)
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x < 2 /\ x' = x + 1]_x
Q == TRUE => [](ENABLED (CASE x < 1 -> FALSE))
====
SPECIFICATION Spec
PROPERTY Q
