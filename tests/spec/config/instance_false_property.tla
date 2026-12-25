---- MODULE instance_false_property ----
\* FALSE passed through an instance is seen as TLC sees it: the spec is trivially false.
EXTENDS Integers
VARIABLE x
I == INSTANCE Echo
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
Prop == I!Id(FALSE) /\ []TRUE
====
SPECIFICATION Spec
PROPERTY Prop
\* options: -deadlock
