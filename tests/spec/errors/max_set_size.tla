---- MODULE max_set_size ----
\* TLC fails to build a set of more elements than -maxSetSize: here in an
\* assumption, a set of all its elements. A set it never builds, as an
\* interval, is not bounded.
\* options: -maxSetSize 100
EXTENDS Naturals, FiniteSets
ASSUME Cardinality(1..1000) = 1000
ASSUME Cardinality({x \in 1..100 : TRUE}) = 100
ASSUME Cardinality({x \in 1..101 : TRUE}) = 101
====
