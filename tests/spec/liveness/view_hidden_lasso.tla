---- MODULE view_hidden_lasso ----
\* options: -fp 9
\* Under a VIEW that hides states TLC goes on from a successor it just
\* generated, not the state kept: the cycle goes through 4 (#356).
EXTENDS Naturals
VARIABLE s
Init == s \in {1, 2, 5}
Next == s' \in <<{4}, {2, 4}, {1, 5}, {2, 3, 4}, {1, 2}>>[s]
Spec == Init /\ [][Next]_s
P == (s = 1) ~> (s = 2)
V == s % 2
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
VIEW V
