---- MODULE cardinality_record_huge_singletons ----
\* The size of a record set whose fields are sets of one huge value.
EXTENDS Naturals, FiniteSets, TLC
ASSUME PrintT(Cardinality([only : [SUBSET (1..36) -> {"z"}]]))
VARIABLE idle
Start == idle = TRUE
Step == UNCHANGED idle
====
INIT Start
NEXT Step
