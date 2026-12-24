---- MODULE back_into_root ----
\* The lasso's cycle passes other states and comes back into the state it
\* starts in: it goes back to that state, as TLC since 8650790 (tlaplus#1559;
\* before, TLC printed it stuttering, which WF_s(A) rules out).
\* options: -fp 0
EXTENDS Naturals
VARIABLE s
Init == s \in {2, 5}
Next == s' \in <<{1, 4}, {4}, {1, 5}, {1, 3, 4}, {}>>[s]
A == s' \in <<{1, 4}, {}, {1}, {3}, {}>>[s]
Spec == Init /\ [][Next]_s /\ WF_s(A)
P == (TRUE ~> (s \in {1, 4})) ~> FALSE
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
