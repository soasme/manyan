---- MODULE CaseGuard ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
\* The guards are about the state: each holds at one moment and not another.
Cycle == [](CASE x = 0 -> <>(x = 1) [] x = 1 -> <>(x = 2) [] x = 2 -> <>(x = 0))
Wrong == [](CASE x = 0 -> <>(x = 5) [] x = 1 -> <>(x = 2) [] x = 2 -> <>(x = 0))
Other == [](CASE x = 0 -> []<>(x = 1) [] OTHER -> <>(x = 0))
NotOther == [](CASE x = 0 -> []<>(x = 1) [] OTHER -> []~(x = 0))
====
