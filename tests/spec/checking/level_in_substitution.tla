---- MODULE level_in_substitution ----
\* Nor is an instance's function of a constant substituted with TLCGet; TLC's level bound counts
\* TLCGet as of a state (#1157).
EXTENDS Naturals, TLC
VARIABLE n
I == INSTANCE Inner WITH C <- TLCGet("level")
Init == n = 0
Next == n < 3 /\ n' = n + 1
Small == I!f[1] < 3
====
INIT Init
NEXT Next
INVARIANT Small
CHECK_DEADLOCK FALSE
