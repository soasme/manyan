---- MODULE level_of_operator_given_on ----
\* An operator that gives another on as an argument: the formula is of state level,
\* though `*` is of constant level to SANY (#1183).
EXTENDS Naturals
VARIABLE x
Ap(O(_), a) == O(a)
T(z) == x * 1 < 2
U(z) == Ap(T, 0)
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == <>(Ap(U, 0))
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
