---- MODULE property_false_conjunct ----
\* (tlx-005) A property's conjunct that is the constant FALSE makes the
\* spec trivially false before any state is computed.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == [](x >= 0) /\ FALSE
====
SPECIFICATION Spec
PROPERTY Prop
