---- MODULE tree ----
\* A binary tree's levels, wide and few, under a property that reads TLCGet,
\* which is checked once the search ends (#1499).
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x > 0 /\ x' \in {2 * x, 2 * x + 1} /\ x' <= 1200000
Spec == Init /\ [][Next]_x
Holds == [](x >= 0 => [](TLCGet("queue") >= 0))
====
SPECIFICATION Spec
PROPERTY Holds
CHECK_DEADLOCK FALSE
