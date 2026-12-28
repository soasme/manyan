---- MODULE CaseClash ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
\* At x = 1 both guards are true and their arms differ: TLA+ leaves the value open there.
Clash == [](CASE x >= 1 -> <>(x = 0) [] x <= 1 -> <>(x = 2) [] OTHER -> TRUE)
====
