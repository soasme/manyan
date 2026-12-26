---- MODULE times_mutual ----
\* And mutually recursive ones; `*` is of constant level to SANY, by
\* Naturals' a*b == TRUE, and reads n all the same (#1125).
EXTENDS Naturals
VARIABLE n
RECURSIVE A(_), B(_)
A(k) == IF k = 0 THEN 0 ELSE B(k)
B(k) == n * 1 + A(k - 1)
Init == n = 0
Next == n < 3 /\ n' = n + 1
Small == A(1) < 2
====
INIT Init
NEXT Next
INVARIANT Small
CHECK_DEADLOCK FALSE
