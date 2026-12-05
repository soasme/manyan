---- MODULE set_unsorted_cardinality ----
\* A set whose elements do not compare fails where TLC sorts it: counting
\* it, in Cardinality.
EXTENDS FiniteSets
ASSUME Cardinality({1, "a"}) = 2
====
