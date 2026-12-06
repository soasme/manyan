---- MODULE counterexample_subset_written ----
\* A counterexample's states, as TLC rebuilds them each from the one
\* before, hold SUBSET S as it was made, printed as written.
EXTENDS Naturals, TLC
VARIABLES x, y
Init == x = SUBSET (1..7) /\ y = 0
Next == y' = 1 - y /\ x' = x
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
Prop == <>(y = 2)
====
SPECIFICATION Spec
PROPERTY Prop
