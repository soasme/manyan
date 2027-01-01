---- MODULE ActCdotPair ----
\* A \cdot B of two actions: Inc then Step, each reads the state the other leaves:
\* (0, 0), (1, 1), (2, 2), (3, 3), and no step from (3, 3). TLC runs \cdot only with
\* -Dtlc2.tool.impl.Tool.cdot=true, and answers as here.
EXTENDS Naturals
VARIABLES x, y
Inc == x' = x + 1 /\ y' = y
Step == y' = y + 1 /\ x' = x
Init == x = 0 /\ y = 0
Next == x < 3 /\ (Inc \cdot Step)
Spec == Init /\ [][Next]_<<x, y>>
====
