---- MODULE times_choose ----
\* And one with a CHOOSE; `*` is of constant level to SANY, by
\* Naturals' a*b == TRUE, and reads n all the same (#1125).
EXTENDS Naturals
VARIABLE n
Pick(k) == CHOOSE i \in 0..9 : i = n * k
Init == n = 0
Next == n < 3 /\ n' = n + 1
Small == Pick(1) < 2
====
INIT Init
NEXT Next
INVARIANT Small
CHECK_DEADLOCK FALSE
