---- MODULE equality_lazy_set ----
\* TLC enumerates a set it keeps as written to compare it with a value of
\* another kind, and names it by its elements.
EXTENDS Naturals, TLC
S == SUBSET (1..7)
ASSUME S = 3
====
