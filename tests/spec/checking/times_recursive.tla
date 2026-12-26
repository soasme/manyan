---- MODULE times_recursive ----
\* A recursive operator that multiplies a variable is evaluated in each state; `*` is of constant level to SANY, by
\* Naturals' a*b == TRUE, and reads n all the same (#1125).
EXTENDS Naturals
VARIABLE n
RECURSIVE Times(_)
Times(k) == IF k = 0 THEN 0 ELSE n * 1 + Times(k - 1)
Init == n = 0
Next == n < 3 /\ n' = n + 1
Small == Times(1) < 2
====
INIT Init
NEXT Next
INVARIANT Small
CHECK_DEADLOCK FALSE
