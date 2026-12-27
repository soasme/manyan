---- MODULE fcnset_empty_domain ----
\* [{} -> R] is one function: TLC does not ask R, here a UNION it cannot
\* enumerate.
EXTENDS Integers, FiniteSets, TLC
R == UNION {2..4, Nat}
ASSUME PrintT(Cardinality([{} -> R]))
ASSUME PrintT(IsFiniteSet([{} -> R]))
ASSUME PrintT([{} -> R] = {<<>>})
====
