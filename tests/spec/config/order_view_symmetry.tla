---- MODULE order_view_symmetry ----
\* TLC refuses a constant view before it looks up the symmetry.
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
SYMMETRY Zz
VIEW Const
