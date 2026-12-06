---- MODULE member_fcnset_lambda ----
\* A function over Nat in a set of functions: TLC cannot count Nat.
EXTENDS Naturals, TLC
ASSUME [x \in Nat |-> x] \in [1..2 -> SUBSET (1..7)]
====
