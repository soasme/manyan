---- MODULE constant_invariant_false_tlc ----
\* TLC refuses such a model as it reads the configuration (#1248).
CONSTANT T
VARIABLE x
F == FALSE
Uses == T
Init == x = 0
Next == x' = 1
====
CONSTANT T <- F
INIT Init
NEXT Next
INVARIANT Uses
CHECK_DEADLOCK FALSE
