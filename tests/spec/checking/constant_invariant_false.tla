---- MODULE constant_invariant_false ----
\* options: -strict
\* semantics: an invariant that is constant FALSE is FALSE in every initial state (#1248)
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
