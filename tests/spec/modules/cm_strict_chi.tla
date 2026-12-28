---- MODULE cm_strict_chi ----
\* semantics: ChiSquare by its definition, TRUE (#1270).
\* options: -strict
EXTENDS Integers, Statistics, TLC
ASSUME PrintT(ChiSquare(<<1, 1>>, <<100, 1>>, "0.1"))
====
