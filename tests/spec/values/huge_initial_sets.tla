---- MODULE huge_initial_sets ----
\* Initial states are taken one at a time, so one of a set too large to
\* hold is reported before the rest are made. (soasme/manyan#406)
EXTENDS Integers
VARIABLES pick, triple, number
Begin == /\ pick \in SUBSET (101..160)
         /\ triple \in (1..2000) \X (1..2000) \X (1..2000)
         /\ number \in ((0 - 2147483647) .. 2147483647)
Move == UNCHANGED <<pick, triple, number>>
Never == pick # pick
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
INVARIANT Never
