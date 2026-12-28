---- MODULE CaseReach ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
\* The guards are true together at no state the specification reaches, whatever else x could be.
Reach == [](CASE x \in 0..2 -> <>(x = 1) [] x \in 3..5 -> <>(x = 7))
====
