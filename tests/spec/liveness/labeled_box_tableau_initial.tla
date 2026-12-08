---- MODULE labeled_box_tableau_initial ----
\* (tlc-010) A labeled []P is evaluated in the tableau on each initial state
\* as it is computed: x = 2 makes P false, x = 3 fails, and the failure is
\* what TLC reports.
\* options: -deadlock
EXTENDS Integers, Sequences
VARIABLE x
Init == x \in {1, 2, 3}
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Prop == L :: [](<<TRUE, FALSE>>[x])
====
SPECIFICATION Spec
PROPERTY Prop
