---- MODULE ActCdot ----
\* A \cdot B: two increments in one step: 0, 2, 4, and no step from 4. TLC does
\* not support \cdot (without its incomplete -Dtlc2.tool.impl.Tool.cdot), so
\* only manyan-sem answers it.
EXTENDS Naturals
VARIABLE x
Inc == x' = x + 1
Init == x = 0
Next == (Inc \cdot Inc) /\ x < 4
Spec == Init /\ [][Next]_x
====
