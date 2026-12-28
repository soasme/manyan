---- MODULE order_constraint_view ----
\* TLC looks up the constraints before the view.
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
CONSTRAINT Zz
VIEW Zz
