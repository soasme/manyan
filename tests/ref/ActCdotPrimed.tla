---- MODULE ActCdotPrimed ----
\* A primed variable of B is read in the state A leaves: y' = x' in B is the x' of B, and
\* A's x' is the x of B, so Inc \cdot Copy takes (0, 0) to (2, 2), (2, 2) to (4, 4) and stops.
\* TLC runs \cdot only with -Dtlc2.tool.impl.Tool.cdot=true, and answers as here.
EXTENDS Naturals
VARIABLES x, y
Inc == x' = x + 1 /\ y' = y
Copy == x' = x + 1 /\ y' = x'
Init == x = 0 /\ y = 0
Next == x < 4 /\ (Inc \cdot Copy)
Spec == Init /\ [][Next]_<<x, y>>
====
