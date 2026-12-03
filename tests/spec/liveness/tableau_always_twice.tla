---- MODULE tableau_always_twice ----
\* The negation <>([]TRUE /\ []TRUE): TLC keeps both conjuncts, so it is
\* a formula for the tableau, not <>[]TRUE, and the lasso is TLC's.
\* options: -fp 0 -deadlock
VARIABLE s
Succ == <<{1, 2}, {1, 2, 3}, {2}>>
Init == s = 2
Next == s' \in Succ[s]
Spec == Init /\ [][Next]_s
P == ([]TRUE) ~> FALSE
====
SPECIFICATION Spec
PROPERTY P
