---- MODULE view_cut_after_error ----
\* #1639: Next fails on the initial state after making a successor. TLC's
\* temporal checks keep it and report Prop violated; under a VIEW, which
\* makes the successors again, the same error ended the check of Prop.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == (x = 0 /\ x' = 1) \/ (x = 0 /\ 1 \in "a" /\ x' = 2)
Spec == Init /\ [][Next]_x
Prop == TRUE => [](x > 5)
V == x
====
SPECIFICATION Spec
PROPERTY Prop
VIEW V
