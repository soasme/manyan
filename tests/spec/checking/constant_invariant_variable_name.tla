---- MODULE constant_invariant_variable_name ----
\* (tlc-017) TLC's bound on a definition's level looks each name in its
\* body up among the variables: a bound identifier, parameter or LET
\* definition named x, used, counts as VARIABLE x, and the constant-level
\* invariant that calls it is not warned of. Unused (Pick) or named
\* otherwise (Image), it is.
EXTENDS Naturals, NameHelper
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Bound == Range(<<1, 2>>) = {1, 2}
Param == Inc(1) = 2
Let == Twice(1) = 2
Unused == Pick(1) = 1
Other == Image(<<1, 2>>) = {1, 2}
====
INIT Init
NEXT Next
INVARIANT Bound Param Let Unused Other
