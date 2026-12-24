---- MODULE Narrow ----
\* A level of few states with many successors, then one of many states with one each:
\* the workers' parts are sized by the successors of this level, not of the one before.
EXTENDS Naturals
VARIABLES a, bb, lvl
Init == a \in 1..3 /\ bb = 0 /\ lvl = 0
Next == \/ lvl = 0 /\ a' \in 1..300 /\ bb' \in 1..300 /\ lvl' = 1
        \/ lvl = 1 /\ lvl' = 2 /\ a' = a % 7 /\ bb' = bb % 11
====
