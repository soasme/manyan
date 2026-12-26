---- MODULE choose_large_subset ----
\* CHOOSE takes the subsets of a large set in turn, as \E does, so it needs
\* only those up to the first that holds. (soasme/manyan#408)
EXTENDS Integers, FiniteSets, TLC
ASSUME PrintT(CHOOSE row \in SUBSET (41..68) : Cardinality(row) = 3 /\ 43 \in row)
ASSUME PrintT(CHOOSE row \in SUBSET (1..40) : Cardinality(row) = 2)
====
