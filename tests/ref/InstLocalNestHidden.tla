---- MODULE InstLocalNestHidden ----
\* Helper of InstLocalNestLib is LOCAL: not seen through an instance of it
\* with a parameter: not proved.
EXTENDS Naturals
I(a) == INSTANCE InstLocalNestLib WITH d <- a
ASSUME I(1)!Helper = 41
====
