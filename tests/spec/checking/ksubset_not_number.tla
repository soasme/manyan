---- MODULE ksubset_not_number ----
\* TLC's kSubset checks its first argument first (#1160).
EXTENDS Integers, FiniteSetsExt, TLC
ASSUME PrintT(kSubset("a", 5) = {})
====
