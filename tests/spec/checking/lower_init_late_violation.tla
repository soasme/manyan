---- MODULE lower_init_late_violation ----
\* An Init long enough that -jit stores its later states packed and checks
\* them by the invariants' code (specs/init-checks): the one state that
\* violates Inv, the last, is still reported as the engine reports it.
EXTENDS Naturals
VARIABLE f
Init == f \in [1 .. 11 -> 0 .. 2] /\ \A i \in 1 .. 30 : f[1] + i > 0
Next == UNCHANGED f
Inv == \E i \in 1 .. 11 : f[i] # 2
====

INIT Init
NEXT Next
INVARIANT Inv
