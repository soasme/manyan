---- MODULE forced_argument_conjunct ----
\* As TLC, an argument whose value was computed is that value where it is a
\* conjunct again: its disjunction gives no second successor. (#865)
EXTENDS Naturals
VARIABLE n
Guarded(b) == b = TRUE /\ b /\ b /\ n' = n
Start == n = 0
Step == Guarded(n = 0 \/ n = 0)
====
INIT Start
NEXT Step
