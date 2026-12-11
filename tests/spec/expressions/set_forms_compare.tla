---- MODULE set_forms_compare ----
\* Sets TLC keeps as their definitions compare by their parts, and
\* [S -> T] of a T of one element has one element, whatever S is
\* (EmptySetEqAssume of TLC's test-model).
EXTENDS Naturals, Integers, FiniteSets, TLC
ASSUME PrintT([Nat -> {"d1"}] = [Nat -> {"d1"}])
ASSUME PrintT([Nat -> {"d1"}] # [Int -> {"d1"}])
ASSUME PrintT([{"d1"} -> Nat] # [{"d1"} -> Int])
ASSUME PrintT([SUBSET Nat -> {"d1"}] = [SUBSET Nat -> {"d1"}])
ASSUME PrintT([n1 : Nat, n2 : {"d1"}] # [n1 : Int, n2 : {"d1"}])
ASSUME PrintT((STRING \X {"d1"}) = (STRING \X {"d1"}))
ASSUME PrintT(SUBSET (1..64) = SUBSET (1..64))
ASSUME PrintT([Nat -> {}] = [Int -> {}])
ASSUME PrintT(Cardinality([Nat -> {"d1"}]))
ASSUME PrintT(Cardinality([(SUBSET (1..40)) -> {"d1"}]))
ASSUME PrintT(Cardinality([(UNION {1..2000000, {"a"}}) -> {"d1"}]))
ASSUME PrintT(Cardinality(SUBSET [(SUBSET (1..40)) -> {"d1"}]))
ASSUME PrintT(IsFiniteSet([Nat -> {"d1"}]))
====
