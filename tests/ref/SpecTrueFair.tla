---- MODULE SpecTrueFair ----
\* A fairness conjunct that is constant TRUE (a conjunction over no
\* index) adds no fairness: Spec still allows every behavior of
\* Init /\ [][Next]_x, and x moves, so []P fails.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
F == \A i \in {} : WF_x(Next)
Spec == Init /\ [][Next]_x /\ F
P == [](x = 0)
U == [x : 0..2]
====
