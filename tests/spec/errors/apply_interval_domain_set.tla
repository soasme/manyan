---- MODULE apply_interval_domain_set ----
\* A function TLC computed over an interval takes only an integer.
EXTENDS Naturals, TLC
VARIABLE v
Init == v = [x \in 1..3 |-> x]
Next == v' = [v EXCEPT ![1] = v[SUBSET (1..7)]]
====
INIT Init
NEXT Next
