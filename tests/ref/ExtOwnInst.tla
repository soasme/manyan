---- MODULE ExtOwnInst ----
\* A module that extends one with an instance of a module of its own:
\* proved as written.
EXTENDS ExtOwnInstXA
Inv == v \in 0..2 /\ (J!Zero \/ v > 0)
====
