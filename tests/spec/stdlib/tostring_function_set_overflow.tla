---- MODULE tostring_function_set_overflow ----
\* ToString of a set of functions counts its domain though the range is
\* empty, and fails when the domain has more than 2^31 - 1 elements
\* (upstream EmptySetEqAssume).
EXTENDS Naturals, TLC
ASSUME PrintT(ToString([((1..50000) \X (1..50000)) -> {}]))
====
