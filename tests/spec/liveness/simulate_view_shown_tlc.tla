\* options: -view -simulate num=3 -seed 5 -depth 6
---- MODULE simulate_view_shown_tlc ----
\* The same as TLC, the states shown by the VIEW.
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x' = x + 1
D == x' = x + 10
Next == A \/ D
V == x % 3
Lt == (x = 1) ~> (x = 1000)
====
INIT Init
NEXT Next
VIEW V
PROPERTY Lt
