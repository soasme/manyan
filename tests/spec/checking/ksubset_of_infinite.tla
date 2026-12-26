---- MODULE ksubset_of_infinite ----
\* TLC answers kSubset(k, S) of an infinite S for k <= 0 (#970).
EXTENDS Integers, FiniteSets, FiniteSetsExt, TLC
ASSUME PrintT(<<kSubset(0, Nat), kSubset(-1, Nat), kSubset(0, STRING), Cardinality(kSubset(0, Int))>>)
ASSUME PrintT(<<kSubset(0, SUBSET Nat) = {{}}, {} \in kSubset(0, Nat)>>)
====
