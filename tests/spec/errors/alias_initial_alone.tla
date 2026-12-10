---- MODULE alias_initial_alone ----
\* A behavior of the initial state alone, as of an error in its step, TLC
\* prints as the state is, not by the ALIAS; with a successor, by it.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 /\ Assert(FALSE, 7)
A == [y |-> x]
====
INIT Init
NEXT Next
ALIAS A
CHECK_DEADLOCK FALSE
