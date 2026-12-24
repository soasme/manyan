\* A filter of [D -> {}] over an infinite D is empty, as TLC: [D -> {}] has
\* no element to filter, as it has none to enumerate (#254).
---- MODULE filter_fcnset_empty_range ----
EXTENDS Naturals, Integers, FiniteSets
VARIABLE x
Init == x = <<{f \in [Nat -> {}] : TRUE}, Cardinality({f \in [Int -> {}] : f = f}),
              \E f \in {g \in [Nat -> {}] : TRUE} : TRUE, {f \in [1..2 -> {}] : TRUE}>>
Next == x' = x
Inv == x[2] > 0
====
INIT Init
NEXT Next
INVARIANT Inv
