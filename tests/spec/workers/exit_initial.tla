---- MODULE exit_initial ----
\* options: -workers 4
\* TLCSet("exit") in Init of more states than the workers' least level:
\* no state is expanded, as with one worker.
EXTENDS Naturals, TLC
VARIABLES n
Init == n \in 0..299 /\ TLCSet("exit", TRUE)
Next == n < 400 /\ n' = n + 1
====
INIT Init
NEXT Next
