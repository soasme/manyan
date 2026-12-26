---- MODULE level_of_lambda_given_on ----
\* A LAMBDA called inside an operator argument: the formula is of state level,
\* though `*` is of constant level to SANY (#1183).
EXTENDS Naturals
VARIABLE x
Ap(O(_), a) == O(a)
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == <>(Ap(LAMBDA w : Ap(LAMBDA z : x * 1 < 2, 0), 0))
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
