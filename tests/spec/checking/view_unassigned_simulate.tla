---- MODULE view_unassigned_simulate ----
\* options: -simulate num=5 -depth 20 -seed 152
\* A successor that leaves y unassigned is reported under a VIEW as without
\* one; the VIEW is not evaluated on it.
EXTENDS Naturals
VARIABLES x, y
Init == x = {} /\ y = FALSE
Next == x = {} /\ \/ (x' = {1, 4} \/ y' = FALSE)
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
