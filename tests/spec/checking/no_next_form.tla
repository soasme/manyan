---- MODULE no_next_form ----
\* No next-state action is reported before the temporal formulas are
\* looked at, as TLC does (#1370).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ ([][Next]_x \/ [][x' = x]_x)
P == [](x < 2)
====
SPECIFICATION Spec
PROPERTY P
