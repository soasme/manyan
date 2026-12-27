---- MODULE function_of_two_over_non_set ----
\* A function of two arguments over a non-set is left unevaluated, as TLC, as
\* one of one argument is: ReflexiveTransitiveClosure(R, 5) is one (#1350).
EXTENDS Integers, TLC
ASSUME PrintT([x, y \in 5 |-> 1])
ASSUME PrintT([x \in {1}, y \in "a" |-> x])
ASSUME PrintT(DOMAIN [x \in 5 |-> 1])
====
