---- MODULE Lock ----
\* open:
\* A lock, set and cleared in turn: the abstract specification
\* MutexLockI refines through INSTANCE.
VARIABLE locked
Init == locked = FALSE
Next == (~locked /\ locked' = TRUE) \/ (locked /\ locked' = FALSE)
Spec == Init /\ [][Next]_locked
====
