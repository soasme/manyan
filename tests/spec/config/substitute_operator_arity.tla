---- MODULE substitute_operator_arity ----
\* A declared operator replaced by a definition without arguments.
EXTENDS Naturals
CONSTANT F(_, _)
Two == 2
VARIABLE n
Init == n = 0
Next == n < F(1, 1) /\ n' = n + 1
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANT F <- Two
