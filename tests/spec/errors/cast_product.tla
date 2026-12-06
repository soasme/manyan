---- MODULE cast_product ----
\* TLC keeps S \X T as a SetOfTuplesValue.
EXTENDS Naturals, TLC
ASSUME ((1..2) \X (1..2)) + 1 = 1
====
