---- MODULE view_hidden_constraints ----
\* options: -deadlock -fp 70
\* a VIEW that hides states, with both constraints: TLC's
\* counterexample. (#356)
EXTENDS Naturals
VARIABLE s
Succ == <<{2, 3, 4, 5}, {1, 2, 3, 5}, {3, 4}, {}, {1, 2, 5}>>
Init == s \in {1, 5}
Next == s' \in Succ[s]
Spec == Init /\ [][Next]_s
P == LET P0 == (((s * 1) \in {1, 2}) ~> ((FALSE) \/ (TRUE))) IN P0
V == s % 3
C == s \in {1, 2, 4, 5}
AC == s' \in {2, 3, 4, 5}
P2 == []<>(s \in {3, 5})
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
VIEW V
CONSTRAINT C
ACTION_CONSTRAINT AC
PROPERTY P2
