---- MODULE property_init_error_invariant ----
\* (tlc-026) A temporal property fails on the initial state, and the
\* invariant would fail there too: TLC's replay skips the property, meets
\* the invariant's error, and prints its positions under the property's
\* message, exit 75.
\* options: -deadlock -workers 1
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Prop == <>(1 % x > 0)
Inv == CASE x = 7 -> TRUE
====
SPECIFICATION Spec
PROPERTY Prop
INVARIANT Inv
