---- MODULE order_spec_and_init ----
\* TLC refuses SPECIFICATION with INIT before it looks either up.
EXTENDS Naturals
VARIABLE v
Two == 2
Init == v = 0
Next == v < 2 /\ v' = v + 1
Spec == Init /\ [][Next]_v
CFalse == FALSE
Const == TRUE
====
SPECIFICATION Spec
INIT Zz
