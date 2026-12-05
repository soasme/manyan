---- MODULE assumption ----
\* options: -tool
\* An assumption that is false.
EXTENDS Naturals
CONSTANT N
ASSUME N > 3
VARIABLE x
Init == x = 0
Next == x' = x
====
CONSTANT N = 2
INIT Init
NEXT Next
