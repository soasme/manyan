---- MODULE enabled_let_primed ----
\* A LET name for a primed variable, used under ENABLED: the definition is
\* expanded there, so its prime is of ENABLED's own successor.
EXTENDS Naturals, TLC
VARIABLES pos, aux
Init == pos = 0 /\ aux = 0
Walk == pos < 3 /\ pos' = pos + 1 /\ UNCHANGED aux
Jumps == LET ahead == pos'
         IN /\ ENABLED (ahead = pos + 2 /\ aux' = aux)
            /\ ~ENABLED (ahead = pos + 2 /\ pos' = pos + 1 /\ aux' = aux)
====
INIT Init
NEXT Walk
INVARIANT Jumps
CHECK_DEADLOCK FALSE
