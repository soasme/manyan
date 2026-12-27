---- MODULE sets_of_empty_operands ----
\* A function set from an empty domain, and a product or record set with an
\* empty operand before a non-set, never read the non-set, as TLC (#1320).
EXTENDS Naturals, FiniteSets, TLC
ASSUME PrintT(<<[{} -> 1], [1..0 -> "a"], [{} -> {}]>>)
ASSUME PrintT(<<{} \X 1, {1} \X {} \X 2>>)
ASSUME PrintT([a : {}, b : 1])
ASSUME PrintT(Cardinality([1..0 -> 5]) = 1)
====
