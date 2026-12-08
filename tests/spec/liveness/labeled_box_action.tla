---- MODULE labeled_box_action ----
\* (tlc-013) A label directly on [][A]_v: TLC does not take it as an action
\* property and rejects the formula.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == lbl :: [][x' >= x]_x
====
SPECIFICATION Spec
PROPERTY Prop
