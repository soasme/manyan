---- MODULE lor_no_bullet ----
\* \lor starts no bulleted list, as SANY (#1235).
EXTENDS TLC
A == \lor TRUE
     \/ FALSE
ASSUME PrintT(A)
====
