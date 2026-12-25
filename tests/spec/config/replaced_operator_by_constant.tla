---- MODULE replaced_operator_by_constant ----
\* <- TRUE, FALSE or BOOLEAN for an operator with parameters: its value, whatever it is applied to.
EXTENDS Naturals, TLC
CONSTANT C(_)
P(a) == a < 2
Q(a, b) == a = b
R(S) == S
F(G(_)) == G(3)
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
ASSUME PrintT(<<P(7), Q(1, 1), R(3), F(P), C(0)>>)
Inv == P(x) /\ ~Q(x, x) /\ C(x) /\ R(x) = BOOLEAN
====
INIT Init
NEXT Next
CONSTANT P <- TRUE
CONSTANT Q <- FALSE
CONSTANT R <- BOOLEAN
CONSTANT C <- TRUE
INVARIANT Inv
\* options: -deadlock
