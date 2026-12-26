---- MODULE property_counter_initial ----
\* A counter in a temporal property is read as the search comes to the
\* state: the diameter is 1 at the initial state, so TLC finds Prop violated.
\* options: -workers 1
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = IF x < 5 THEN x + 1 ELSE x
Prop == (TLCGet("diameter") > 3) \/ <>(x = 9)
Spec == Init /\ [][Next]_x
====
SPECIFICATION Spec
PROPERTY Prop
