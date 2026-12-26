---- MODULE level_of_junction ----
\* A call in one side of a disjunction: the formula is of state level,
\* though `*` is of constant level to SANY (#1183).
EXTENDS Naturals
VARIABLE x
Ap(O(_), a) == O(a)
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == <>(FALSE \\/ Ap(LAMBDA z : x * 1 < 2, 0))
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
