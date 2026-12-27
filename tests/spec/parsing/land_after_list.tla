---- MODULE land_after_list ----
\* \land in the bullets' column is infix, applied to the whole list, as SANY (#1235).
EXTENDS TLC
A == /\ FALSE
     \land FALSE => TRUE
ASSUME PrintT(A)
====
