---- MODULE forall_empty_property ----
\* semantics: \A over the empty set is TRUE, so Prop holds.
\* TLC: forall_empty_property_tlc.
\* options: -strict
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == (x < 2 /\ x' = x + 1) \/ UNCHANGED x
Spec == Init /\ [][Next]_x
Prop == \A q \in {} : <>(x = q)
====
SPECIFICATION Spec
PROPERTY Prop
