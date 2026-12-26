---- MODULE ksubset_counted ----
\* TLC counts a kSubset, and compares it by that count, without building it
\* (#409).
EXTENDS Naturals, FiniteSets, FiniteSetsExt, TLC
ASSUME PrintT(<<IsFiniteSet(kSubset(7, 101..140)), Cardinality(kSubset(7, 101..140))>>)
ASSUME PrintT(<<kSubset(2, 1..50) # SUBSET (1..50), kSubset(7, 101..140) = kSubset(7, 101..140)>>)
ASSUME PrintT(<<Cardinality(kSubset(0, 1..50)), Cardinality(kSubset(51, 1..50)), Cardinality(kSubset(16, 1..33))>>)
ASSUME PrintT(<<kSubset(1, 1..1) = SUBSET {1}, kSubset(1, 1..3) = {{1}, {2}, {3}}>>)
====
