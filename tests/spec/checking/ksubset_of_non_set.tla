---- MODULE ksubset_of_non_set ----
\* TLC refuses kSubset(k, S) of an S that is no set, though S is <<>>, of which SUBSET S is {{}}.
EXTENDS Integers, FiniteSets, FiniteSetsExt, TLC
ASSUME PrintT(kSubset(1, <<>>))
====
