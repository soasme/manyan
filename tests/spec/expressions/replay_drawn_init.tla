---- MODULE replay_drawn_init ----
\* After a violation TLC rebuilds the behavior for its POSTCONDITIONs, but
\* its Init draws other values there: it finds no drawn initial state, and
\* runs no step again, so Next prints once less per step. (#1850)
\* options: -fp 0 -seed 1
EXTENDS Integers, Randomization, TLC
VARIABLES x, z
Init == x \in RandomSubset(3, 1..100000) /\ z = 0
Next == UNCHANGED x /\ z' = z + 1 /\ PrintT(<<"next", z>>)
Stays == z < 2
====
INIT Init
NEXT Next
INVARIANT Stays
