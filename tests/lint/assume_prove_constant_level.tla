---- MODULE assume_prove_constant_level ----
\* A constant in an ASSUME ... PROVE, or reached from one through what it
\* calls, is at most an action, as SANY bounds it: no temporal formula is
\* substituted for it (Manyan allowed it).
VARIABLE x
I == INSTANCE assume_prove_constant_level_inner WITH D <- [](x = 0), E <- TRUE
J == INSTANCE assume_prove_constant_level_inner WITH D <- TRUE, E <- <>(x = 0)
K == INSTANCE assume_prove_constant_level_inner WITH D <- x', E <- x
====
