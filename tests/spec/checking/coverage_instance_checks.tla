\* options: -coverage 60
\* -coverage through an unnamed INSTANCE: as TLC, what the configuration
\* names (INIT, the invariant and the constraints) is headed at the
\* INSTANCE statement, where SANY locates the definitions it makes.
---- MODULE coverage_instance_checks ----
EXTENDS Naturals
VARIABLE n
INSTANCE CoverageHeaders
====
INIT Init
NEXT Next
INVARIANT NonNeg
CONSTRAINT Small
ACTION_CONSTRAINT Up
CHECK_DEADLOCK FALSE
