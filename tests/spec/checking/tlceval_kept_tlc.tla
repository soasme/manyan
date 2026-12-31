---- MODULE tlceval_kept_tlc ----
\* TLC keeps the first value of a TLCEval of a constant whose context binds
\* nothing, so C passes in the state of level 3 (#1293).
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == x < 4 /\ x' = x + 1
C == TLCEval(TLCGet("level")) < 3
====
INIT Init
NEXT Next
INVARIANT C
CHECK_DEADLOCK FALSE
