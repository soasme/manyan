---- MODULE property_init_error ----
\* (tlc-026) A temporal property fails on the one initial state: TLC
\* replays the initial states for the error's positions, but skips the
\* property of a state it has seen, meets nothing, and exits 255.
\* options: -deadlock -workers 1
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Prop == <>(1 % x > 0)
====
SPECIFICATION Spec
PROPERTY Prop
