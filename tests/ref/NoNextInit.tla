---- MODULE NoNextInit ----
\* One initial state and no next-state action: TLC stops with "No next state
\* actions defined", so the model answers nothing of a deadlock.
VARIABLE x
Init == x = 0
Spec == Init
====
