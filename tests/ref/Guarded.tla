---- MODULE Guarded ----
\* A condition on x' before x' is given: ENABLED cannot be enumerated,
\* so fairness is unknown without a universe, and decided with one.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' >= 0 /\ x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
U == [x : 0..2]
P == []<>(x = 2)
====
