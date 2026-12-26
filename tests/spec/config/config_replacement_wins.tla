---- MODULE config_replacement_wins ----
\* With both K = TRUE and K <- Other, TLC takes the replacement, so K is
\* FALSE and violated in the initial state (#848).
CONSTANT K
VARIABLE a
I == a = 0
N == UNCHANGED a
Other == FALSE
====
INIT I
NEXT N
INVARIANT K
CONSTANT K = TRUE
CONSTANT K <- Other
CHECK_DEADLOCK FALSE
