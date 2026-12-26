---- MODULE deadlock_cut_fps ----
\* A deadlock with temporal properties, in a level the workers expand past
\* 2^16 states: Manyan reports it as it merges the level, and the temporal
\* checks' cut there takes TLC's fingerprints itself; it gave the workers
\* that job too, within the level, and waited on them for ever.
\* Checked with workers by the suite's run with -workers 4. (make fuzz
\* workers, round 1223.)
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == /\ ~(x = 200 /\ y = 200)
        /\ \/ x < 399 /\ x' = x + 1 /\ y' = y
           \/ y < 399 /\ y' = y + 1 /\ x' = x
Spec == Init /\ [][Next]_<<x, y>>
P == <>(x = 399)
\* On a busy machine TLC's periodic liveness check finds P violated before
\* the search reaches the deadlock.
\* oracle options: -lncheck final
====
SPECIFICATION Spec
PROPERTY P
