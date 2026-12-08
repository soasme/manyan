---- MODULE labeled_box_tableau_invariant ----
\* (tlc-008) As labeled_box_tableau, with an invariant the initial state
\* violates: TLC reports the tableau's error, then the violation.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Inv == x # 0
Prop == lab :: []((x \div 0) = 1)
====
SPECIFICATION Spec
INVARIANT Inv
PROPERTY Prop
