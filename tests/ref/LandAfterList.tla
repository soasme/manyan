---- MODULE LandAfterList ----
\* \land and \lor are the infix /\ and \/, never bullets (SANY, TLC a121004; #1257): a
\* \land in the column of a bullet list reads (/\ FALSE) \land FALSE => TRUE, which is TRUE.
EXTENDS TLC
A == /\ FALSE
     \land FALSE => TRUE
ASSUME PrintT(A)
ASSUME A
====
