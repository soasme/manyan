---- MODULE CaseArg ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Spec == Init /\ [][Next]_x /\ WF_x(Next)
\* The CASE is an operator's temporal argument: the answer's theorem is of the
\* formula, its guards settled (`CalmIn`); `tsem` covers it since the guards of a
\* CASE read through closures are taken as `den` reads them (unit A5).
Box(F) == []F
Turns == Box(CASE x = 0 -> <>(x = 1) [] x = 1 -> <>(x = 0))
====
