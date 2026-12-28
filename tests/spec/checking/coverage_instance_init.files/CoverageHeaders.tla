\* The module coverage_instance_checks, coverage_instance_spec and
\* coverage_instance_init instantiate.
---- MODULE CoverageHeaders ----
EXTENDS Naturals
VARIABLE n
Init == n = 0
Next == n < 3 /\ n' = n + 1
Small == n <= 2
NonNeg == n >= 0
Up == n' > n
Spec == Init /\ [][Next]_n
====
