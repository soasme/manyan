---- MODULE trace_spec_back ----
\* The trace spec of a lasso back to a state: a property of its two
\* states, a step from the last back to it, and a view that tells the
\* states of the lasso apart by their place in it.
\* options: -generateSpecTE
EXTENDS Naturals
VARIABLE x, y
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 3 /\ y' = 1 - y
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
Prop == <>(x = 5)
====
SPECIFICATION Spec
PROPERTY Prop
