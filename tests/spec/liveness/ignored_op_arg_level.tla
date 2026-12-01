---- MODULE ignored_op_arg_level ----
\* An operator that ignores its operator parameter has constant level even
\* when given a state-level operator argument, as SANY computes it (manyan-015).
\* options: -deadlock
VARIABLE x
Init == x \in BOOLEAN
Next == x' \in BOOLEAN
Spec == Init /\ [][Next]_x
Op(P(_)) == FALSE
Wrap(Q(_)) == Op(Q)
L(p) == x
P1 == Op(L) ~> []<><<x' # x>>_x
P2 == Op(LAMBDA p : x) ~> []<><<x' # x>>_x
P3 == (LET L2(p) == x IN Op(L2)) ~> [][x' = x]_x
P4 == Op(L) ~> WF_x(x' = x)
P5 == Op(L) ~> SF_x(x' = x)
P6 == [](Op(L) => []<><<x' # x>>_x)
P7 == Wrap(L) ~> []<><<x' # x>>_x
====
SPECIFICATION Spec
PROPERTY P1
PROPERTY P2
PROPERTY P3
PROPERTY P4
PROPERTY P5
PROPERTY P6
PROPERTY P7
