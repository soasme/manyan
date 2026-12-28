---- MODULE view_error_initial ----
\* TLC lists only Init's position where the VIEW fails on an initial state.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
V == 1 \div x
====
INIT Init
NEXT Next
VIEW V
