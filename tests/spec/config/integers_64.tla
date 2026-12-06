---- MODULE integers_64 ----
\* options: -integers 64
\* With 64 bits, the configuration's numbers past 2^31 - 1 are read.
EXTENDS Integers, TLC
CONSTANT N
VARIABLE x
Init == x = N
Next == x < N + 2 /\ x' = x + 1
Inv == PrintT(x)
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTANT N = 3000000000
