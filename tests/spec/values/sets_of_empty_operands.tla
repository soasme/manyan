---- MODULE sets_of_empty_operands ----
\* A function set from an empty domain, and a product or record set with an
\* empty operand before a non-set, never read the non-set, as TLC (#1320).
EXTENDS Naturals, FiniteSets, Sequences, TLC
ASSUME PrintT(<<[{} -> 1], [1..0 -> "a"], [{} -> {}]>>)
ASSUME PrintT(<<{} \X 1, {1} \X {} \X 2>>)
ASSUME PrintT([a : {}, b : 1])
ASSUME PrintT(Cardinality([1..0 -> 5]) = 1)
\* An earlier part that holds a non-set is not sized to see if it is empty.
ASSUME PrintT(Len(<<[a : [b : 1], c : 2]>>))
ASSUME PrintT(Len(<<([b : 1] \X 2)>>))
ASSUME PrintT(Len(<<[[b : 1] -> 2]>>))
ASSUME PrintT(Len(<<[a : ({3} \X 1), c : 2]>>))
ASSUME PrintT(Len(<<[[x : [b : 1]] -> 2]>>))
ASSUME PrintT(Len(<<[a : SUBSET [b : 1], c : 2]>>))
====
