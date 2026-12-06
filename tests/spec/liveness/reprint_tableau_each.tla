---- MODULE reprint_tableau_each ----
\* TLC builds a graph for each property with a tableau, and generates a
\* state's successors again where each graph meets the state anew: Next
\* prints again for each, the initial state's twice.
\* options: -fp 0
EXTENDS Naturals, TLC
VARIABLE l
Init == l = 1
Next == l < 4 /\ l' = l + 1 /\ PrintT(<<"step", l>>)
Spec == Init /\ [][Next]_l
P == [](l <= 3 => [](l > 0))
Q == [](l <= 2 => [](l > 0))
====
SPECIFICATION Spec
PROPERTY P Q
CHECK_DEADLOCK FALSE
