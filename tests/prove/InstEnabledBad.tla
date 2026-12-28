---- MODULE InstEnabledBad ----
\* InstEnabled's false twin: only Goal is open
\* open: Goal
I == INSTANCE InstEnabledN WITH v <- 0
THEOREM Goal == ~I!Moves
OBVIOUS
====
