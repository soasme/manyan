---- MODULE subset_equality_and_size ----
\* Equality and size of SUBSET of a larger set.
EXTENDS Naturals, FiniteSets, TLC
ASSUME PrintT(<<SUBSET (101..129) = SUBSET (101..129), SUBSET (101..129) = SUBSET (102..130), Cardinality(SUBSET (101..129))>>)
====
CHECK_DEADLOCK FALSE
