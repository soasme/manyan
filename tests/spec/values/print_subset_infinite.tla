---- MODULE print_subset_infinite ----
\* Assert prints SUBSET Nat as written; PrintT cannot count Nat.
EXTENDS Naturals, TLC
ASSUME Assert(TRUE, SUBSET Nat)
ASSUME PrintT(SUBSET {x \in Nat : x > 1})
====
