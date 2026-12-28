---- MODULE invariant_constant_given_rows ----
\* As an invariant, the table is the constant it equals.
EXTENDS Naturals
CONSTANT C
VARIABLE x
Init == x = 0
Next == x' = x
====
CONSTANT C(1) = 2
INIT Init
NEXT Next
INVARIANT C
