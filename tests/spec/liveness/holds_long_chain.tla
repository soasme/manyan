\* A chain longer than the 1024 states the check during the search starts
\* at: its frontier, whose successors are not found yet, must not close a
\* behavior that stutters there for good (#1307).
---- MODULE holds_long_chain ----
EXTENDS Naturals
N == 3000
VARIABLE l
Init == l = 1
Next == l < N /\ l' = l + 1
Spec == Init /\ [][Next]_l /\ WF_l(Next)
Ends == <>(l = N)
Passes == (l = 5) ~> (l = N)
====
SPECIFICATION Spec
PROPERTIES Ends Passes
CHECK_DEADLOCK FALSE
