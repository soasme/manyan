---- MODULE view_sums_spec ----
\* Under a VIEW alone, {1, 4} and {2, 3} are two states, though their
\* elements sum alike: the second is reached and breaks the invariant.
EXTENDS Naturals
VARIABLE x
Init == x = {}
Next == x = {} /\ (x' = {1, 4} \/ x' = {2, 3})
Inv == x # {2, 3}
vars == x
====
INIT Init
NEXT Next
INVARIANT Inv
VIEW vars
CHECK_DEADLOCK FALSE
