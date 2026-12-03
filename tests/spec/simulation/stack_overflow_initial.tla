---- MODULE stack_overflow_initial ----
\* A recursive function that never ends, applied in Init of a simulation:
\* TLC's Java stack overflows out of its simulator, which prints no counts.
\* options: -simulate num=1 -seed 3
EXTENDS Naturals
VARIABLE x
f[n \in Nat] == f[n + 1]
Init == x = f[0]
Next == UNCHANGED x
====
INIT Init
NEXT Next
