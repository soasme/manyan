---- MODULE ActCdotRec ----
\* ActCdot in a module with a recursive function (no recursive operator) that Next does not read:
\* manyan-sem proves it, the function carried to the depth \cdot is searched at.
EXTENDS Naturals
VARIABLE x
Inc == x' = x + 1
f[n \in Nat] == IF n = 0 THEN 0 ELSE f[n - 1] + 1
Init == x = 0
Next == (Inc \cdot Inc) /\ x < 4
Spec == Init /\ [][Next]_x
====
