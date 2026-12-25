---- MODULE compare_set_difference_unsorted ----
EXTENDS Integers, Sequences, FiniteSets, TLC
ASSUME PrintT({7} \in {7, <<8>>} \ {9})
====
