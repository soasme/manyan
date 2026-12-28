---- MODULE ksubset_k_not_natural ----
\* TLC checks kSubset's first argument before its second.
EXTENDS Integers, FiniteSets, FiniteSetsExt, TLC
ASSUME PrintT(kSubset("a", <<>>))
====
