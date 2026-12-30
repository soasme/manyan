---- MODULE InstLocalHidden ----
\* The LOCAL Helper of InstLocalLib is not seen through an instance of it:
\* SANY refuses it.
EXTENDS Naturals
VARIABLE v
I(a) == INSTANCE InstLocalLib WITH d <- a
ASSUME I(1)!Helper = 41
Init == v = 0
Next == v' = v
====
