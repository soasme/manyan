---- MODULE invariant_before_report ----
\* <>(x = 30) is violated among the first 1024 states, by the cycle at x = 5,
\* and Inv fails at x = 20, at about 2000 states: the invariant is reported, as TLC
\* reports it, and not the property found first. 100 behaviours side by side,
\* one for each z, so that the trace stays short. (#1989)
EXTENDS Naturals
VARIABLES x, y, z
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in 1..100
Up == y = 0 /\ x < 30 /\ x' = x + 1 /\ UNCHANGED <<y, z>>
Spin == x = 5 /\ y' = 1 - y /\ UNCHANGED <<x, z>>
Done == x = 30 /\ UNCHANGED vars
Next == Up \/ Spin \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Reach == <>(x = 30)
Inv == x # 20
====
SPECIFICATION Spec
PROPERTY Reach
INVARIANT Inv
