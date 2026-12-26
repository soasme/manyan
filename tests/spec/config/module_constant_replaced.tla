---- MODULE module_constant_replaced ----
\* c <- [M] op names a definition of M, never a declared constant: TLC
\* refuses the line, where Manyan dropped it and checked without it.
EXTENDS Naturals
CONSTANT N
VARIABLE v
Two == 2
Init == v = 0
Next == v < N /\ v' = v + 1
====
INIT Init
NEXT Next
CONSTANT N = 3
CONSTANT N <- [module_constant_replaced] Two
