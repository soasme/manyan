---- MODULE substitute_constant_arity ----
\* A declared constant replaced by an operator of another number of
\* arguments, though the specification applies neither.
EXTENDS Naturals
CONSTANT Cap
Plus(a, b) == a + b
VARIABLE n
Init == n = 0
Next == n' = n
====
INIT Init
NEXT Next
CONSTANT Cap <- Plus
