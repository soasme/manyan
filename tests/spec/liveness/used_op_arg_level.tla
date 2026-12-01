---- MODULE used_op_arg_level ----
\* When the operator uses its operator parameter, the application inherits
\* the argument's state level and an action under ~> is rejected (manyan-015).
\* options: -deadlock
VARIABLE x
Init == x \in BOOLEAN
Next == x' \in BOOLEAN
Spec == Init /\ [][Next]_x
OpU(P(_)) == P(1) /\ FALSE
WrapU(Q(_)) == OpU(Q)
L(p) == x
Prop == WrapU(L) ~> []<><<x' # x>>_x
====
SPECIFICATION Spec
PROPERTY Prop
