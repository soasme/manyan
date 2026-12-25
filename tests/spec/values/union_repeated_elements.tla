---- MODULE union_repeated_elements ----
\* A set written with an element twice, joined, cut or subtracted, has it
\* once, whichever side it is on.
EXTENDS Integers, FiniteSets, TLC
ASSUME PrintT({5, 4, 5} \cup (3 .. 4))
ASSUME PrintT((3 .. 4) \cup {5, 4, 5})
ASSUME PrintT({5, 4, 5} \ {9})
ASSUME PrintT({5, 4, 5} \cap {5})
ASSUME PrintT({n % 3 : n \in 1 .. 7} \cup {1})
ASSUME PrintT(UNION {{8, 6}, {6, 7}})
ASSUME Cardinality({5, 4, 5} \cup {4, 4}) = 2
====
