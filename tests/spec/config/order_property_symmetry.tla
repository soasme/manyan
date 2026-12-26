---- MODULE order_property_symmetry ----
\* TLC looks up the properties before the symmetry.
EXTENDS Naturals
VARIABLE v
Two == 2
Init == v = 0
Next == v < 2 /\ v' = v + 1
Spec == Init /\ [][Next]_v
CFalse == FALSE
Const == TRUE
====
INIT Init
NEXT Next
PROPERTY Zz
SYMMETRY Zz
