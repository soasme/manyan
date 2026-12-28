---- MODULE cm_strict_chi_tlc ----
\* TLC's override, kept without -strict (#1270).
EXTENDS Integers, Statistics, TLC
ASSUME PrintT(ChiSquare(<<1, 1>>, <<100, 1>>, "0.1"))
====
