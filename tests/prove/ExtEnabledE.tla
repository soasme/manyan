---- MODULE ExtEnabledE ----
EXTENDS Naturals
VARIABLE q
Try(A) == ENABLED (q' = 1 /\ A)
====
