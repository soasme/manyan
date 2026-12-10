---- MODULE trace_rebuild_runtime_exception_continue ----
\* options: -continue
\* As trace_rebuild_runtime_exception, with -continue: TLC's replay of the
\* step fails as a FingerprintException, which has no message, so it prints
\* only the behavior, then the error as one it cannot fingerprint, at the
\* replay's call stack. (fuzz-check 1217.)
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ (x' = 1 \/ (<<1>>[2] = 1 /\ x' = 2))
Inv == x # 1
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
