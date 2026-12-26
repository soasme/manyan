---- MODULE ksubset_args_set ----
\* kSubset's second argument is no set: TLC's message (#1160).
EXTENDS FiniteSetsExt, TLC
ASSUME PrintT(kSubset(1, <<1>>))
====
