---- MODULE OpNestCl ----
\* An operator applied to a state-level argument that itself calls an operator
\* on it (N(a) == M(a)), with and without a CASE inside, the argument the variable
\* or a definition of it.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
Y == x
M(a) == [](a >= 0)
N(a) == M(a)
N3(a) == N(a)
MBad(a) == [](a >= 1)
NBad(a) == MBad(a)
Total(a) == CASE a = 0 -> [](x \in 0..2) [] a >= 1 -> [](x \in 0..2)
TotalN(a) == Total(a)
BadC(a) == CASE a = 0 -> [](x = 0) [] a >= 1 -> [](x = 0)
BadCN(a) == BadC(a)
Outer(a) == CASE a = 0 -> N(a) [] a >= 1 -> N(a)
PNest == N(x)
PNestY == N(Y)
PNest3 == N3(x)
PNest3Y == N3(Y)
PNestBad == NBad(x)
PNestBadY == NBad(Y)
PCaseNest == TotalN(x)
PCaseNestY == TotalN(Y)
PCaseNestBad == BadCN(x)
PCaseNestBadY == BadCN(Y)
POuter == Outer(x)
POuterY == Outer(Y)
====
