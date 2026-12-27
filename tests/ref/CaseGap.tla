---- MODULE CaseGap ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
\* At x = 2 no guard is true and there is no OTHER: TLA+ leaves the value open there.
Gap == [](CASE x = 0 -> <>(x = 1) [] x = 1 -> <>(x = 2))
====
