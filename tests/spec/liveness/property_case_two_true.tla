---- MODULE property_case_two_true ----
\* Two guards TRUE: TLA+'s CASE is an arm of either, which is not known, so
\* the property is not decided as property_case_box_action's is, and stays
\* one TLC's tableau cannot take.
\* options: -deadlock
EXTENDS Naturals
VARIABLE x, y
vars == <<x, y>>
x0 == <<x>>
N == 2
Prop == CASE N > 0 -> [][x']_x0
          [] N > 1 -> [][y']_x0
Init == (x = TRUE) /\ (y = TRUE)
Next == (x' = ~x) /\ (y' = x)
Spec == Init /\ [][Next]_vars
====
SPECIFICATION Spec
PROPERTY Prop
