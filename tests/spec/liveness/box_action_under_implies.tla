---- MODULE box_action_under_implies ----
\* (apalache-temporal-005) [][A]_v as an operand of => is no conjunct TLC
\* checks as an action property, and not of the forms <>[]A or []<>A.
EXTENDS Integers
VARIABLES x, step
Init == x = TRUE /\ step = 0
Next == (step < 5 /\ x' = ~x /\ step' = step + 1) \/ UNCHANGED <<x, step>>
Spec == Init /\ [][Next]_<<x, step>>
Prop == [][step <= 3]_x
Liveness == TRUE => Prop
====
SPECIFICATION Spec
PROPERTY Liveness
