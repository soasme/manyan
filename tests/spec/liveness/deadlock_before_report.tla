---- MODULE deadlock_before_report ----
\* <>(x = 30) is violated among the first 1024 states, by the cycle at x = 5,
\* and x = 20 has no successor, at about 2000 states: the deadlock is reported, as TLC
\* reports it, and not the property found first. 100 behaviours side by side,
\* one for each z, so that the trace stays short. (#1989)
EXTENDS Naturals
VARIABLES x, y, z
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in 1..100
Up == y = 0 /\ x < 20 /\ x' = x + 1 /\ UNCHANGED <<y, z>>
Spin == x = 5 /\ y' = 1 - y /\ UNCHANGED <<x, z>>
Next == Up \/ Spin
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Reach == <>(x = 30)
====
SPECIFICATION Spec
PROPERTY Reach
