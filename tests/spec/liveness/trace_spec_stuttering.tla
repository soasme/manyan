---- MODULE trace_spec_stuttering ----
\* The trace spec of a behavior that ends stuttering: the property that
\* its last state does not hold forever.
\* options: -generateSpecTE
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == <>(x = 5)
====
SPECIFICATION Spec
PROPERTY Prop
