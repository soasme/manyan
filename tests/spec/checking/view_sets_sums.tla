---- MODULE view_sets_sums ----
\* Under a VIEW, the fingerprint kept for a state is found again by a hash of
\* its variables; sets whose elements sum alike ({1, 4} and {2, 3}), and atoms
\* of other kinds that are as much (FALSE and 0), are still different states.
EXTENDS Naturals
VARIABLES x, y
Init == x = {} /\ y = FALSE
Next == x = {} /\ \/ (x' = {1, 4} /\ y' = FALSE)
                   \/ (x' = {2, 3} /\ y' = FALSE)
                   \/ (x' = {} /\ y' = 0)
Inv == x # {2, 3}
vars == <<x, y>>
====
INIT Init
NEXT Next
INVARIANT Inv
VIEW vars
CHECK_DEADLOCK FALSE
