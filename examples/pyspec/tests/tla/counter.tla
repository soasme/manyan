---- MODULE counter ----
EXTENDS Integers
CONSTANT N
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % N
InRange == x >= 0 /\ x < N
ReachesTop == []<>(x = N - 1)
Spec == Init /\ [][Next]_<<x>> /\ WF_<<x>>(Next)
====
