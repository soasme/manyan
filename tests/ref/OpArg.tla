---- MODULE OpArg ----
\* Operators as arguments: a LAMBDA, a definition's name, a LET operator's.
EXTENDS Naturals
VARIABLE x
Pick(S, P(_)) == CHOOSE s \in S : P(s) /\ \A t \in S : P(t) => s <= t
Bump(n) == n + 1
Apply(F(_), v) == F(v)
Init == x = Pick(0..5, LAMBDA s : s > 2)
Next == x < 6 /\ x' = LET Twice(G(_), v) == G(G(v)) IN Apply(Bump, x) + Twice(LAMBDA y : y, 0)
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Inv == x \in 3..6
Moves == <>(x = 6)
====
