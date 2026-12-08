---- MODULE op_arg_primed ----
\* A primed argument passed on through an operator argument is evaluated
\* with the next state, in Next and under ENABLED (manyan-011).
\* options: -deadlock
EXTENDS Naturals
VARIABLE x
Id(a) == a
Ap(Op(_), v) == Op(v)
F(acc, e) == acc
RECURSIVE K(_, _, _)
K(Op(_, _), v, n) == IF n = 0 THEN v ELSE K(Op, Op(v, n), n - 1)
Init == x = 0
Next == Ap(Id, x' = 1 - x)
Spec == Init /\ [][Next]_x
Inv == x \in {0, 1} /\ ENABLED Ap(Id, x' = x) /\ ENABLED K(F, x' = x, 1)
====
SPECIFICATION Spec
INVARIANT Inv
