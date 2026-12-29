---- MODULE specification_takes_argument ----
\* SPECIFICATION naming an operator of a parameter is refused.
VARIABLE x
Spec(v) == x = v /\ [][x' = x]_x
====
SPECIFICATION Spec
