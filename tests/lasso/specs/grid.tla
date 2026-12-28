---- MODULE grid ----
EXTENDS Naturals
\* 3721 states: two counters to 60; Corner is passed by, not always.
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Right == x < 60 /\ x' = x + 1 /\ y' = y
Up == y < 60 /\ y' = y + 1 /\ x' = x
Spec == Init /\ [][Right \/ Up]_vars /\ WF_vars(Right \/ Up)
Reached == <>(x = 60 /\ y = 60)
Corner == <>(x = 60 /\ y = 0)
Climbs == (x = 30) ~> (x = 60)
====
SPECIFICATION Spec
PROPERTY Reached
PROPERTY Corner
PROPERTY Climbs
