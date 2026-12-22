---- MODULE N2 ----
\* v' is bounded, so a checker can enumerate ENABLED's next states.
EXTENDS Naturals
VARIABLES u, v
A == (u' = u) /\ (v' \in {u, 1 - u}) /\ (v' # v)
B(d) == ENABLED d
C == B(A)
====
