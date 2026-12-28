---- MODULE ksubset_near_full ----
\* TLC lists a kSubset's elements without walking SUBSET S, which here has far
\* too many; a constant definition is evaluated before any ASSUME (#1413).
EXTENDS Naturals, FiniteSets, FiniteSetsExt, TLC
AllOfThem == kSubset(30, 1..30)
ASSUME PrintT(AllOfThem = {1..30})
ASSUME PrintT(Cardinality(UNION kSubset(27, 1..28)))
ASSUME PrintT({Cardinality(s) : s \in kSubset(39, 1..40)})
ASSUME PrintT(\A s \in kSubset(29, 1..30) : Cardinality(s) = 29)
ASSUME PrintT(Cardinality({x \in kSubset(2, 1..64) : 7 \in x}))
ASSUME PrintT(CHOOSE s \in kSubset(2, 1..40) : 39 \in s /\ 40 \in s)
ASSUME PrintT(<<kSubset(2, 1..4), kSubset(0, 1..4), kSubset(5, 1..4)>>)
====
CHECK_DEADLOCK FALSE
