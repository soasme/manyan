---- MODULE ActCdotBad ----
\* ActCdot in a module with a recursive operator: it is not flat, so \cdot is not of the
\* fragment and manyan-sem proves nothing of it, though it still answers the model.
EXTENDS Naturals
VARIABLE x
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Inc == x' = x + 1
Init == x = Fact(0) - 1
Next == (Inc \cdot Inc) /\ x < 4
Spec == Init /\ [][Next]_x
====
