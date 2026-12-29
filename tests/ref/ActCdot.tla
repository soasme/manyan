---- MODULE ActCdot ----
\* A \cdot B: two increments in one step. manyan-sem has no composition of
\* actions, so it says unknown rather than guess (TLC without its cdot
\* property refuses it too).
EXTENDS Naturals
VARIABLE x
Inc == x' = x + 1
Init == x = 0
Next == (Inc \cdot Inc) /\ x < 4
Spec == Init /\ [][Next]_x
====
