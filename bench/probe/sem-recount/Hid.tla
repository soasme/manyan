---- MODULE Hid ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Spec == Init /\ [][Next]_x
P == \EE h : [](h \in {0, 1})
Q == \AA h : [](h \in {0, 1})
Cd == [][Next \cdot Next]_x
E == ENABLED (Next \cdot Next)
THEOREM Spec => [](x \in 0..1)
====
