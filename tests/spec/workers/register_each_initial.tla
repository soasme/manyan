\* options: -workers 4
\* A register an invariant sets on each initial state, which the search runs
\* itself: the workers forked as Init was computed must see it (#1466).
---- MODULE register_each_initial ----
EXTENDS Naturals, TLC
VARIABLES x, y
ASSUME TLCSet(2, 0)
Init == x \in 1..600 /\ y = 0
Next == y < TLCGet(2) /\ y' = y + 1 /\ UNCHANGED x
Inv == IF y = 0 THEN TLCSet(2, 3) ELSE TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
