---- MODULE ExtEnabled ----
\* rejects: INSTANCE ExtEnabledN, which extends a module with ENABLED
VARIABLE q
INSTANCE ExtEnabledN
THEOREM Goal == Try(q' = 2)
====
