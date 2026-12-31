---- MODULE enabled_strengthened ----
\* ENABLED of Next with a conjunct more (specs/enabled-edges) is not ENABLED Next: no step reaches 7.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ (x' = x + 1 \/ x' = x + 2)
Spec == Init /\ [][Next]_x
Never == [](x = 0 => ENABLED Next /\ ~ENABLED (Next /\ x' = 7) /\ ENABLED (Next /\ x' = 2))
====
SPECIFICATION Spec
PROPERTY Never
CHECK_DEADLOCK FALSE
