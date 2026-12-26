---- MODULE ksubset_not_set ----
\* kSubset's second argument is a set: a tuple is none, the empty one too (#1015).
EXTENDS Integers, FiniteSetsExt, TLC
ASSUME PrintT(kSubset(-1, {1}))
ASSUME PrintT(kSubset(1, <<>>))
====
