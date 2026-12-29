---- MODULE InstLocal ----
\* An instance, with or without parameters, of a module with a LOCAL
\* definition: proved as written. Helper is not seen through it.
EXTENDS Naturals
VARIABLE v
I(a) == INSTANCE InstLocalLib WITH d <- a
J == INSTANCE InstLocalLib WITH d <- 2
Init == v = 0
Next == v < 9 /\ \/ I(1)!Bump
                 \/ J!Bump
Inv == v <= 10 /\ I(3)!Pub(1) = 45 /\ J!Pub(0) = 43
====
