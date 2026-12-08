---- MODULE temporal_exists_domain_error ----
\* (tlc-011) The bound of an \E around a temporal formula fails to evaluate:
\* TLC says it cannot handle the formula.
\* options: -deadlock
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Prop == \E q \in {1} \o <<>> : <>(x = q)
====
SPECIFICATION Spec
PROPERTY Prop
