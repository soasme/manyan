---- MODULE instance_without_needed_arg ----
\* An INSTANCE leaves out the arguments an operator of the name of its constant needs.
EXTENDS Naturals
---- MODULE Frame ----
CONSTANT Edge
Both == Edge(1, 2)
    ====
Edge(a) == a
Whole == INSTANCE Frame
VARIABLE zz
Begin == zz = 0
Move == zz' = zz
====
