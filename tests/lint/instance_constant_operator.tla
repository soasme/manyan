---- MODULE instance_constant_operator ----
\* A constant of no parameters, met by an operator of its name with some, is
\* a wrong number of arguments at the INSTANCE, as SANY, implicit or not.
EXTENDS Naturals
---- MODULE Frame ----
CONSTANT Edge
VARIABLE vv
Both == Edge
    ====
Edge(a) == a
Whole == INSTANCE Frame
Hole == INSTANCE Frame WITH Edge <- Edge, vv <- 1
Hole2 == INSTANCE Frame WITH Edge <- Edge(1), vv <- 1
Hole3 == INSTANCE Frame WITH Edge <- 5, vv <- 1
Hole4(Edge) == INSTANCE Frame WITH vv <- 2
VARIABLE vv
====
