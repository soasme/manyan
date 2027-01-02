---- MODULE fair_call_part_of_state ----
\* WF_x of a call whose steps change y alone: <<B(1)>>_x is never true, so
\* it is never enabled, and a behavior that flips x for ever is fair.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A(n) == x' = 1 - x /\ y' = y
B(n) == y' = 1 - y /\ x' = x
Next == A(1) \/ B(1)
Spec == Init /\ [][Next]_<<x, y>> /\ WF_x(B(1))
Moves == <>(y = 1)
====
SPECIFICATION Spec
PROPERTY Moves
CHECK_DEADLOCK FALSE
