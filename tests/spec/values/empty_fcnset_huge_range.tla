---- MODULE empty_fcnset_huge_range ----
\* No function from {} is counted by its range, one past 32 bits included,
\* and IsFiniteSet asks an empty range first (#875).
EXTENDS Integers, FiniteSets, TLC
H == -7..2147483646
ASSUME PrintT(<<IsFiniteSet([{} -> H]), Cardinality([{} -> H])>>)
====
