---- MODULE equality_subset_infinite ----
\* SUBSET Nat cannot be enumerated to compare it with a string.
EXTENDS Naturals, TLC
ASSUME SUBSET Nat = "a"
====
