---- MODULE ActCdotOrder ----
\* A \cdot B is A, then B from the state A leaves: Inc \cdot Double takes 0 to 2
\* (0 + 1, then 2 * 1), 2 to 6 and 6 to 14; Double \cdot Inc would take 0 to 1.
\* TLC does not support \cdot, so only manyan-sem answers it.
EXTENDS Naturals
VARIABLE x
Inc == x' = x + 1
Double == x' = 2 * x
Init == x = 0
Next == (Inc \cdot Double) /\ x < 8
Spec == Init /\ [][Next]_x
====
