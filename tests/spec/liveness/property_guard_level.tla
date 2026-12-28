---- MODULE property_guard_level ----
\* A temporal formula's IF on TLCGet("level") is decided before the search, at level 1 (#1132).
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == IF TLCGet("level") > 1 THEN <>(x = 0) ELSE <>(x = 9)
====
SPECIFICATION Spec
PROPERTY Prop
CHECK_DEADLOCK FALSE
