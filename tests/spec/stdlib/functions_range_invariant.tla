---- MODULE functions_range_invariant ----
\* (tlc-017) A constant invariant of CommunityModules' Range, which TLC
\* computes in Java: TLC does not warn that it is constant-level.
EXTENDS Naturals, Functions
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == Range(<<1, 1>>) = {1}
====
INIT Init
NEXT Next
INVARIANT Inv
