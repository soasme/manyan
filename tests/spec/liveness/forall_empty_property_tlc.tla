---- MODULE forall_empty_property_tlc ----
\* (apalache-temporal-003) \A over the empty set around a temporal formula:
\* TLC rejects the property as a tautology, exit 77.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == (x < 2 /\ x' = x + 1) \/ UNCHANGED x
Spec == Init /\ [][Next]_x
Prop == \A q \in {} : <>(x = q)
====
SPECIFICATION Spec
PROPERTY Prop
