---- MODULE map_then_sum_large ----
\* MapThenSumSet and MapThenFoldSet over 1000 elements give the sums.
\* semantics: TLC a121004 has no Java for them and crashes with a StackOverflowError from their recursive definitions.
EXTENDS Naturals, TLC, Folds, FiniteSetsExt
ASSUME PrintT(MapThenSumSet(LAMBDA x : x, 1..1000))
ASSUME PrintT(MapThenFoldSet(LAMBDA a, b : a + b, 0, LAMBDA x : 2, LAMBDA T : CHOOSE t \in T : TRUE, 1..1000))
====
