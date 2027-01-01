---- MODULE ActCdotRecIn ----
\* As ActCdotRec, but Next reads the recursive function, at a depth the \cdot is searched beyond:
\* manyan-sem proof covers it.
EXTENDS Naturals
VARIABLE x
Inc == x' = x + 1
f[n \in Nat] == IF n = 0 THEN 0 ELSE f[n - 1] + 1
Init == x = 0
Next == (Inc \cdot Inc) /\ x < 4 /\ f[1] >= 0
Spec == Init /\ [][Next]_x
====
