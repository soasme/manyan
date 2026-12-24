---- MODULE Flag ----
VARIABLE up
Raise == ~up /\ up' = TRUE
====
