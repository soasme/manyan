---- MODULE tlceval_kept ----
\* options: -strict
\* semantics: TLC.tla defines TLCEval(v) == v, so the level is read in each state (#1293).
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
