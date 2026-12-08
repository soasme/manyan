---- MODULE eventually_in_conjunction ----
\* (apalache-temporal-006) A conjunction with an <> operand under [] or ~>:
\* the [] properties are valid; Missed is violated by a 3-step lasso.
EXTENDS Integers
VARIABLES x, step
Init == x \in BOOLEAN /\ step = 0
Next == (step < 2 /\ x' \in BOOLEAN /\ step' = step + 1) \/ UNCHANGED <<x, step>>
Spec == Init /\ [][Next]_<<x, step>>
Valid == []((x /\ <>x) => x)
ValidToo == []((x /\ <>~x) => <>x) /\ [](~(x /\ <>~x) \/ x)
Missed == (x /\ <>~x) ~> []x
====
SPECIFICATION Spec
PROPERTY Valid ValidToo Missed
