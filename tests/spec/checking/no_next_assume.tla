---- MODULE no_next_assume ----
\* No next-state action is reported before the assumptions, as TLC does (#1370).
VARIABLE x
Init == x = 0
Inv == x = 0
ASSUME FALSE
====
INIT Init
INVARIANT Inv
