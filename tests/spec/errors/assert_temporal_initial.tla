---- MODULE assert_temporal_initial ----
\* A failing Assert in a temporal property's tableau on an initial state:
\* TLC exits 255 there, as for any error (#225).
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == Assert(x = 5, "boom") ~> (x = 2)
====
SPECIFICATION Spec
PROPERTY Prop
