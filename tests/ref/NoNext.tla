---- MODULE NoNext ----
\* A specification with no next-state action and no initial state: there is
\* no state to deadlock, and TLC finds no error.
VARIABLE x
Spec == x \in {}
====
