---- MODULE land_no_bullet ----
\* \land starts no bulleted list, as SANY (#1235).
EXTENDS TLC
A == \land TRUE
     /\ FALSE
ASSUME PrintT(A)
====
