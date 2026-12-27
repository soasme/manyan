---- MODULE Inner ----
EXTENDS Naturals
CONSTANT C
D == C
f[k \in 1..2] == C
RECURSIVE R(_)
R(k) == IF k = 0 THEN C ELSE R(k - 1)
Fn == [k \in 1..2 |-> C]
Ch == CHOOSE v \in {C} : TRUE
Map == {C : k \in 1..2}
Q(a) == \A k \in 1..a : C = C
L == LET v == C IN v
====
