---- MODULE times_instance_function ----
\* An instance substituting a product for a constant evaluates it in each state; `*` is of constant level to SANY, by
\* Naturals' a*b == TRUE, and reads n all the same (#1125).
EXTENDS Naturals
VARIABLE n
I == INSTANCE Inner WITH C <- n * 1
Init == n = 0
Next == n < 3 /\ n' = n + 1
Small == I!f[1] < 2
====
INIT Init
NEXT Next
INVARIANT Small
CHECK_DEADLOCK FALSE
