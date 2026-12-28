---- MODULE init_constant_given_rows ----
\* As the initial predicate too.
CONSTANT C
VARIABLE x
Next == x' = x
====
CONSTANT C(1) = 2
INIT C
NEXT Next
