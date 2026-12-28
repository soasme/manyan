\* options: -coverage 60
\* -coverage of I!Init written in the specification: as TLC, headed I!Init
\* at the name of the INSTANCE statement, as I!Next is.
---- MODULE coverage_instance_init ----
EXTENDS Naturals
VARIABLE n
I == INSTANCE CoverageHeaders
Spec == I!Init /\ [][I!Next]_n
====
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
