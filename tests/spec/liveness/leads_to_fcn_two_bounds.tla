---- MODULE leads_to_fcn_two_bounds ----
\* (apalache-temporal-004) A function constructor with two bound variables on
\* either side of ~>, which the tableau copies into its nodes.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == (x < 2 /\ x' = x + 1) \/ UNCHANGED x
Spec == Init /\ [][Next]_x
F == [a \in {1}, b \in {2} |-> x + a + b]
Left == [a \in {1}, b \in {2} |-> x][<<1, 2>>] = 0 ~> FALSE
Right == x = 0 ~> ([a \in {1}, b \in {2} |-> x][1, 2] = 2)
Holds == F[1, 2] = 3 ~> F[<<1, 2>>] >= 3
====
SPECIFICATION Spec
PROPERTY Holds Right Left
