---- MODULE exists_bound_huge ----
\* (tlc-005) A disjunct of Next quantified over an interval far past the
\* set size bound, never evaluated: its bound is not enumerated.
EXTENDS Integers, Sequences
VARIABLE step
Init == step = 0
Next ==
  \/ (Head(<<>>) = 0 /\ step' = step + 1)
  \/ \E i \in 1 .. 411248002 : step' = step
\* TLC's memory grows with the machine's heap, past the runner's limit on a
\* large one.
\* oracle options: -Xmx1g
====
INIT Init
NEXT Next
