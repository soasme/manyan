\* options: -simulate num=3 -seed 5 -depth 6
---- MODULE simulate_view_tlc ----
\* A VIEW merges a simulated behavior's states, as in TLC (#1207).
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x' = x + 1
D == x' = x + 10
Next == A \/ D
V == 0
Lt == (x = 1) ~> (x = 1000)
====
INIT Init
NEXT Next
VIEW V
PROPERTY Lt
