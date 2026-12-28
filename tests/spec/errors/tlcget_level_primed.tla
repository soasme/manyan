---- MODULE tlcget_level_primed ----
\* TLCGet("level") under a prime, in an action.
EXTENDS Naturals, TLC
VARIABLE n
Init == n = 0
Next == n < 3 /\ n' = TLCGet("level")'
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
