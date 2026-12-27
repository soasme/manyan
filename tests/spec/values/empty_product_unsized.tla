---- MODULE empty_product_unsized ----
\* A product with an empty factor and an infinite set TLC cannot enumerate:
\* TLC says it is finite and tests membership without enumerating it (#1412).
EXTENDS Integers, FiniteSets, TLC
Positive == Nat \ {0}
Left == Positive \X {}
ASSUME PrintT(IsFiniteSet(Left))
ASSUME PrintT(<<1, 2>> \notin Left)
ASSUME PrintT(IsFiniteSet({} \X Positive))
ASSUME PrintT(IsFiniteSet((Nat \ {1}) \X {} \X Positive))
====
CHECK_DEADLOCK FALSE
