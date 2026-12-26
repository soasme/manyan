---- MODULE function_set_empty_domain_wide_range ----
\* [{} -> R] is one function whatever R, an interval too wide to count
\* included (#833).
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 1
Next == x' = x
Ok == Cardinality([{} -> -7..2147483646]) = x
====
INIT Init
NEXT Next
INVARIANT Ok
