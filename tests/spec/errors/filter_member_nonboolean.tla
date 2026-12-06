---- MODULE filter_member_nonboolean ----
\* A filter TLC keeps as written tests a predicate that is not a Boolean.
EXTENDS Naturals, TLC
ASSUME (1 :> 1 @@ 2 :> 1) \in {x \in [1..2 -> 1..2] : x[1] + 1}
====
