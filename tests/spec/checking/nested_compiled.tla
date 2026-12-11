---- MODULE nested_compiled ----
\* Actions and invariants through an instance of an instance: the
\* variables each substitutes, primed and kept, and its constants.
EXTENDS Naturals
VARIABLES x, y
M == INSTANCE NestMid WITH v <- x, u <- y, Lim <- 2
Init == x = 0 /\ y = 0
Next == M!Next
Inv == M!Ok /\ M!I!Ok /\ y <= x
====
INIT Init
NEXT Next
INVARIANT Inv
