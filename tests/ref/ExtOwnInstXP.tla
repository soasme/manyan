---- MODULE ExtOwnInstXP ----
EXTENDS Naturals
CONSTANT d
VARIABLE v
J(b) == INSTANCE NestP WITH c <- b + d
Init == v = J(10)!D(1)
Next == v' = v
====
