---- MODULE fairness_level_named ----
\* A level error of WF, SF, [A]_v or <<A>>_v names the operator as SANY
\* does, $WF and so on, not the prime of its subscript. (make
\* fuzz-lint-oracle seed 1214, from liveness_fair.)
VARIABLES x, y
A == x' = x
Spec == WF_<<x, UNCHANGED y>>(A)
====
