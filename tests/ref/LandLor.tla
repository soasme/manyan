---- MODULE LandLor ----
\* \land and \lor alone, and mixed with /\ and \/ in a bullet list's column: infix, not bullets.
\* The expected values are SANY's grammar read by hand, not checked against TLC
\* but for LandAfterList (#1257).
EXTENDS Naturals
\* alone, as /\ and \/
Alone1 == TRUE \land FALSE
Alone2 == FALSE \lor TRUE
Alone3 == TRUE \land TRUE \land FALSE
\* /\ FALSE, then \land FALSE => TRUE: (/\ FALSE) \land (FALSE) => TRUE
LandAfterAnd == /\ FALSE
                \land FALSE => TRUE
\* \/ TRUE, then \lor FALSE => FALSE: ((\/ TRUE) \lor FALSE) => FALSE
LorAfterOr == \/ TRUE
              \lor FALSE => FALSE
\* \lor after a /\ list, \land after a \/ list
LorAfterAnd == /\ TRUE
               \lor FALSE
LandAfterOr == \/ FALSE
               \land TRUE
\* each as an argument
Apply(op(_, _)) == op(TRUE, FALSE)
ASSUME /\ ~Alone1
       /\ Alone2
       /\ ~Alone3
       /\ LandAfterAnd
       /\ ~LorAfterOr
       /\ LorAfterAnd
       /\ ~LandAfterOr
       /\ ~Apply(\land)
       /\ Apply(\lor)
====
