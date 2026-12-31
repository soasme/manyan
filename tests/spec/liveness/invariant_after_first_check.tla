---- MODULE invariant_after_first_check ----
\* <>(x = 30) is violated by the cycle at x = 15, past the 1024 states of the
\* first check, and Inv fails at x = 20: the invariant is reported, as TLC
\* reports it. (#1989)
EXTENDS Naturals
VARIABLES x, y, z
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in 1..100
Up == y = 0 /\ x < 30 /\ x' = x + 1 /\ UNCHANGED <<y, z>>
Spin == x = 15 /\ y' = 1 - y /\ UNCHANGED <<x, z>>
Done == x = 30 /\ UNCHANGED vars
Next == Up \/ Spin \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Reach == <>(x = 30)
Inv == x # 20
====
SPECIFICATION Spec
PROPERTY Reach
INVARIANT Inv
