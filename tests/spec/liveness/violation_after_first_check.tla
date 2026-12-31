---- MODULE violation_after_first_check ----
\* P's violation is at state -1, expanded past the check at 1024 states: it is
\* reported once the search ends, as no other check comes before 2^20 (#1963).
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in 1..2000
        \/ x \in 1..10000 /\ x' = x + 2000
        \/ x = 2000 /\ x' = -1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == <>(x > 10000)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
