---- MODULE tableau_nested_temporal ----
\* (tlc-performance-003) A property of 12 temporal operators, nested []
\* and <>: TLC's tableau has 680 nodes, and it holds.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == (x < 5 /\ x' = x + 1) \/ UNCHANGED x
Spec == Init /\ [][Next]_x
P == x >= 0
G == []P \/ (P /\ <>~P)
NotG == <>~P /\ (~P \/ []P)
R == []G \/ [][]G \/ (G /\ <>NotG)
====
SPECIFICATION Spec
PROPERTY R
