---- MODULE override_constant_postcondition ----
\* A postcondition of FoldSet is constant to TLC, though its body binds x.
EXTENDS Integers, FiniteSetsExt
VARIABLE x
Init == x = 0
Next == x' = 0
P == FoldSet(+, 0, {1}) = 0
====
INIT Init
NEXT Next
POSTCONDITION P
