---- MODULE init_takes_argument ----
\* INIT naming an operator of a parameter is refused.
VARIABLE x
Init(v) == x = v
Next == x' = x
====
INIT Init
NEXT Next
