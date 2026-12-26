---- MODULE times_set_map ----
\* And one mapping a set; `*` is of constant level to SANY, by
\* Naturals' a*b == TRUE, and reads n all the same (#1125).
EXTENDS Naturals
VARIABLE n
Image(k) == {n * i : i \in 1..k}
Init == n = 0
Next == n < 3 /\ n' = n + 1
Small == \\A v \\in Image(1) : v < 2
====
INIT Init
NEXT Next
INVARIANT Small
CHECK_DEADLOCK FALSE
