---- MODULE max_set_size_operator ----
\* Past -maxSetSize in an operator TLC computes in Java, the error is its
\* method's. The size of a set of functions TLC counts, not builds.
\* options: -maxSetSize 100
EXTENDS Naturals, Sequences, FiniteSets, TLC
ASSUME Cardinality([1..7 -> {0, 1}]) = 128
ASSUME Len(SelectSeq([i \in 1..101 |-> i], LAMBDA e : TRUE)) = 101
====
