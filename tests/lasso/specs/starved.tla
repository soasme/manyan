---- MODULE starved ----
EXTENDS Naturals
\* 2601 states: only X is fair, so Y may never move.
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
X == x' = (x + 1) % 51 /\ y' = y
Y == y' = (y + 1) % 51 /\ x' = x
Spec == Init /\ [][X \/ Y]_vars /\ WF_vars(X)
Around == []<>(x = 0)
Top == <>(y = 50)
Next4 == (y = 3) ~> (y = 4)
Stays == <>[](x = 0)
====
SPECIFICATION Spec
PROPERTY Around
PROPERTY Top
PROPERTY Next4
PROPERTY Stays
