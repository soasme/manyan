---- MODULE huge_next_set ----
\* A next state or ENABLED takes a set too large to hold one element at a
\* time. (soasme/manyan#407)
EXTENDS Naturals
VARIABLE mark
Begin == mark = 50
Move == mark' \in 0..800000000
CanRise == ENABLED (mark' \in 60..900000000 /\ mark' > mark)
Stays == mark = 50
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
INVARIANTS CanRise Stays
