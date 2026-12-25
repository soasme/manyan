---- MODULE stack_overflow_invariant_initial ----
\* An invariant that overflows on an initial state: TLC has no call stack, and says so.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
f[n \in Nat] == f[n]
Inv == f[1] = 1
====
INIT Init
NEXT Next
INVARIANT Inv
