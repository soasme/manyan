---- MODULE OnePointAssume ----
\* An assumption with a form TLC refuses is read as its bounded form too.
EXTENDS Naturals
CONSTANT N
ASSUME \E v : v = N /\ v > 0
VARIABLE x
Init == x = 0
Next == x' = x
====
