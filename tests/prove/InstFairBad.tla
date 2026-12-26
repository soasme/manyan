---- MODULE InstFairBad ----
\* InstFair's false twin: only Goal is open
\* open: Goal
I == INSTANCE InstFairN WITH v <- 0
THEOREM Goal == ~I!Fair
OBVIOUS
====
