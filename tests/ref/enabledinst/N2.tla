---- MODULE N2 ----
VARIABLES u, v
A == (u' = u) /\ (v' # v)
B(d) == ENABLED d
C == B(A)
====
