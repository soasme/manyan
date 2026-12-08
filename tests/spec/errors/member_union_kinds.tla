---- MODULE member_union_kinds ----
\* x \in S \cup T, an element of S not comparable with x: TLC fails checking
\* the function's equality with x, then cannot fingerprint (manyan-006).
\* options: -deadlock
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Inv == x \in {<<0, 0>>} \cup {<<0>>}
====
SPECIFICATION Spec
INVARIANT Inv
