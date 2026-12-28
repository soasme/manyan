---- MODULE ksubset_count_overflow ----
\* A kSubset with more elements than an integer holds fails as in TLC (#409).
EXTENDS Naturals, FiniteSets, FiniteSetsExt
ASSUME Cardinality(kSubset(17, 1..34)) > 0
====
