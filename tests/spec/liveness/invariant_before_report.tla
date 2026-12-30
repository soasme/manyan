---- MODULE invariant_before_report ----
\* <>(x = 3000) is violated among the first 1024 states, by the cycle at
\* x = 500, and Inv fails at x = 2000: the invariant is reported, as TLC
\* reports it, and not the property found first. (#1989)
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Up == y = 0 /\ x < 3000 /\ x' = x + 1 /\ y' = 0
Spin == x = 500 /\ y' = 1 - y /\ x' = x
Done == x = 3000 /\ UNCHANGED vars
Next == Up \/ Spin \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Reach == <>(x = 3000)
Inv == x # 2000
====
SPECIFICATION Spec
PROPERTY Reach
INVARIANT Inv
