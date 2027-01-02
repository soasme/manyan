---- MODULE NoNext ----
\* No initial state and no next-state action: TLC finds no state and no error,
\* so no state deadlocks.
VARIABLE x
Spec == x \in {}
====
