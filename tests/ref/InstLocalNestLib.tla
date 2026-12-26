---- MODULE InstLocalNestLib ----
EXTENDS Naturals
CONSTANT d
LOCAL Helper == 41
J(b) == INSTANCE NestP WITH c <- b + d
E == J(10)!D(1) + Helper
F(y) == J(y)!D(2) - Helper
====
