---- MODULE level_in_function ----
\* A function definition reading TLCGet is not computed once; TLC's level bound counts
\* TLCGet as of a state (#1157).
EXTENDS Naturals, TLC
VARIABLE n
f[k \in 1..2] == TLCGet("level")
Init == n = 0
Next == n < 3 /\ n' = n + 1
Small == f[1] < 3
====
INIT Init
NEXT Next
INVARIANT Small
CHECK_DEADLOCK FALSE
