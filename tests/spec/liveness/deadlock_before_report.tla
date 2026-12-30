---- MODULE deadlock_before_report ----
\* <>(x = 3000) is violated among the first 1024 states, by the cycle at
\* x = 500, and x = 2000 has no successor: the deadlock is reported, as TLC
\* reports it, and not the property found first. (#1989)
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Up == y = 0 /\ x < 2000 /\ x' = x + 1 /\ y' = 0
Spin == x = 500 /\ y' = 1 - y /\ x' = x
Next == Up \/ Spin
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Reach == <>(x = 3000)
====
SPECIFICATION Spec
PROPERTY Reach
