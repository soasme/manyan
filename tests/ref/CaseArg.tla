---- MODULE CaseArg ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Spec == Init /\ [][Next]_x /\ WF_x(Next)
\* The CASE is an operator's temporal argument, which `tsem` is not proved
\* of: the answer's theorem is of the formula, its guards settled (`CalmIn`).
Box(F) == []F
Turns == Box(CASE x = 0 -> <>(x = 1) [] x = 1 -> <>(x = 0))
====
