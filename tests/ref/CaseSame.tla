---- MODULE CaseSame ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
\* Both guards are true at each state, and their arms are the same expression.
Same == [](CASE x >= 0 -> <>(x = 1) [] x <= 2 -> <>(x = 1))
SameBad == [](CASE x >= 0 -> <>(x = 5) [] x <= 2 -> <>(x = 5))
====
