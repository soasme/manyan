---- MODULE interval_to_largest_integer ----
\* An interval ending at the largest integer is enumerated without wrapping.
EXTENDS Integers, TLC, FiniteSets
Last == 2147483647
Eaves == (Last - 2) .. Last
VARIABLE perch
Init == perch \in Eaves
Next == UNCHANGED perch
ASSUME PrintT(<<Cardinality(Eaves), \E n \in Eaves : n = Last, {Last - n : n \in Eaves}>>)
====
INIT Init
NEXT Next
