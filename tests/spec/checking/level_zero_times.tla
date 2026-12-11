---- MODULE level_zero_times ----
\* x * 2 is of constant level by Naturals' a*b == TRUE, as SANY has it,
\* but reads a variable: TLC evaluates Small each time, as it fails
\* without a state, and stops at x = 2. ENABLED keeps it interpreted.
\* options: -deadlock
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 5 /\ x' = x + 1
Small == x * (IF ENABLED Next THEN 2 ELSE 1) < 4
====
INIT Init
NEXT Next
CONSTRAINT Small
