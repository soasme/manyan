---- MODULE power_bounds ----
\* ^ to the bound of 32 bits, and past it.
EXTENDS Integers, TLC
ASSUME PrintT(<<(-2)^31, 2^30, (-1)^2147483647, 1^2147483647, 0^5, 7^0, 46340^2, 3^19>>)
ASSUME PrintT(2^31)
====
