---- MODULE fair_call_same_step ----
\* Two actions with one step: the search keeps the first's label on it, and
\* WF of the second is taken by that step, so the behavior that flips x for
\* ever is fair and <>(x = 5) fails.
EXTENDS Naturals
VARIABLE x
Init == x = 0
A(n) == x' = 1 - x
B(n) == x' = 1 - x
Next == A(1) \/ B(1)
Spec == Init /\ [][Next]_x /\ WF_x(B(1))
Reaches == <>(x = 5)
====
SPECIFICATION Spec
PROPERTY Reaches
CHECK_DEADLOCK FALSE
