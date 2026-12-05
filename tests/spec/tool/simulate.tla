---- MODULE simulate ----
\* options: -tool -simulate num=1 -depth 5 -seed 1
\* Simulation: its progress in the model checker's form.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x < 2
====
INIT Init
NEXT Next
INVARIANT Inv
