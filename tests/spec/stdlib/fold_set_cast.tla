---- MODULE fold_set_cast ----
\* FoldSet's Java takes an Enumerable set, which Nat is not.
EXTENDS Naturals, FiniteSetsExt, TLC
ASSUME PrintT(FoldSet(LAMBDA x, y : x + y, 0, Nat))
====
