---- MODULE NoNext ----
\* A specification with no next-state action: no theorem speaks of a
\* deadlock, which ref does not look for.
VARIABLE x
Spec == x \in {}
====
