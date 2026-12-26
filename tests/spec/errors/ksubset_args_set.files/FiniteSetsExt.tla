---- MODULE FiniteSetsExt ----
EXTENDS Integers, FiniteSets
kSubset(k, S) == { s \in SUBSET S : Cardinality(s) = k }
====
