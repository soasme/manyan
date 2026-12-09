---- MODULE property_init_error_replay ----
\* (tlc-026) A temporal property fails on the first of two initial states:
\* TLC's replay meets the error in the other, and prints its positions
\* under the first's message, exit 75.
\* options: -deadlock -workers 1
EXTENDS Integers
VARIABLE x
Init == x \in {0, -1}
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Prop == <>(1 % x > 0)
====
SPECIFICATION Spec
PROPERTY Prop
