---- MODULE filter_enumerate_nonboolean ----
\* A filter TLC keeps as written, enumerated, its predicate not a Boolean.
EXTENDS Naturals, TLC
ASSUME \E y \in {x \in [1..2 -> 1..2] : x[1] + 1} : TRUE
====
