---- MODULE ksubset_args_k ----
\* kSubset's first argument is no number: TLC's message (#1160).
EXTENDS FiniteSetsExt, TLC
ASSUME PrintT(kSubset("a", 5))
====
