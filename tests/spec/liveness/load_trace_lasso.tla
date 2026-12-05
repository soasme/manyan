---- MODULE load_trace_lasso ----
\* -loadTrace json replays a lasso: past its last state, the view takes
\* the state its last step goes back to for that state, which closes it.
\* options: -loadTrace json trace.json -dumpTrace json trace.json
EXTENDS Naturals
VARIABLE x, y
Init == x = 0 /\ y \in {0, 1}
Next == x' = (x + 1) % 3 /\ y' = 1 - y
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
Prop == <>(x = 5)
====
SPECIFICATION Spec
PROPERTY Prop
