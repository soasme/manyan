---- MODULE instance_enabled_kept_try ----
VARIABLE q
Try(A) == ENABLED (q' = 1 /\ A)
====
