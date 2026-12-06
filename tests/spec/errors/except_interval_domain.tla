---- MODULE except_interval_domain ----
\* EXCEPT selects in a function TLC computed over an interval: a string fails.
EXTENDS Naturals, TLC
VARIABLE v
Init == v = [x \in 1..3 |-> 1]
Next == v' = [v EXCEPT !["a"] = 2]
====
INIT Init
NEXT Next
