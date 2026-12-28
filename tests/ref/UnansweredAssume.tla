---- MODULE UnansweredAssume ----
\* CHOOSE among two values: manyan-sem leaves the assumption open, so no
\* theorem is claimed of it; the one before it stays proved.
EXTENDS Naturals
ASSUME 1 + 1 = 2
ASSUME (CHOOSE x \in {1, 2} : TRUE) = 1
====
