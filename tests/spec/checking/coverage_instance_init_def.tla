\* options: -coverage 60
\* -coverage of Init == B!Init in a specification: as TLC, its line is the
\* reference in Init, not the instantiated module's expression.
---- MODULE coverage_instance_init_def ----
EXTENDS Naturals
VARIABLE n
B == INSTANCE CoverageStep
Init == B!Init
Next == B!Next
Spec == Init /\ [][Next]_n
====
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
