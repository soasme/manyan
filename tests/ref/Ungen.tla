---- MODULE Ungen ----
\* A condition on x' before anything gives x' a value: TLC cannot
\* enumerate it, and ref says unknown, never a state left out.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' > x /\ x' = (x + 1) % 3
U == [x : 0..2]
====
