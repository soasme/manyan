---- MODULE view_successor_atom_unused ----
\* Under a VIEW a successor's predicate that TLC never evaluates fails no
\* check (#798).
EXTENDS Naturals, Sequences
VARIABLE s
Init == s \in {1, 3}
Next == s' \in <<{}, {1}, {3}>>[s]
Spec == Init /\ [][Next]_s
P == FALSE ~> (Head(<<>>) = s)
V == s > 2
====
SPECIFICATION Spec
PROPERTY P
VIEW V
CHECK_DEADLOCK FALSE
