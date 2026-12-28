---- MODULE coverage_deadlock_trace ----
\* -coverage after a deadlock: TLC counts what it evaluates rebuilding the trace.
\* options: -coverage 1 -workers 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
====
INIT Init
NEXT Next

