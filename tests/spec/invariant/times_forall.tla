---- MODULE times_forall ----
\* So is an operator with a \\A over a set; `*` is of constant level to SANY, by
\* Naturals' a*b == TRUE, and reads n all the same (#1125).
EXTENDS Naturals
VARIABLE n
Below(k) == \A i \in 1..k : n * i < 2
Init == n = 0
Next == n < 3 /\ n' = n + 1
Small == Below(1)
====
INIT Init
NEXT Next
INVARIANT Small
CHECK_DEADLOCK FALSE
