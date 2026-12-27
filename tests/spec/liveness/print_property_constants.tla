---- MODULE print_property_constants ----
\* TLC translates a temporal property before it computes the initial states,
\* and prints what its constant parts print: a user-defined operator's body,
\* then the application again (#233). An IF with a constant guard is its
\* branch.
EXTENDS Integers, TLC
VARIABLE x
P(v) == PrintT(v)
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
L == (P("a") /\ P("b")) ~> (x = 1 \/ P("q"))
M == <>(IF P("g") THEN P("t") ELSE P("f"))
====
SPECIFICATION Spec
PROPERTY L
PROPERTY M
CHECK_DEADLOCK FALSE
