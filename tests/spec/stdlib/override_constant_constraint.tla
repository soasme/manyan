---- MODULE override_constant_constraint ----
\* TLC computes C once, as a constant, though FoldSet's body binds x: FALSE is
\* an error (#211).
EXTENDS Integers, FiniteSetsExt
VARIABLE x
Init == x = 0
Next == x' = 0
C == FoldSet(+, 0, {1}) = 0
====
INIT Init
NEXT Next
CONSTRAINT C
