---- MODULE recursive_outside_table ----
\* A recursive function outside its domain in a constant invariant: TLC has made its table to print the first error.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
h[n \in 0..3] == IF n = 0 THEN 1 ELSE h[n-1]
Inv == h[4] = 1
====
INIT Init
NEXT Next
INVARIANT Inv
\* options: -deadlock
