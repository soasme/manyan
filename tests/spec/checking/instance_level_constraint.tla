---- MODULE instance_level_constraint ----
\* A CONSTRAINT on TLCGet through an unnamed INSTANCE is no constant (#1080).
EXTENDS Naturals
VARIABLE x
INSTANCE instance_level_constraint_base
C == TLCGet("level") < 3
====
INIT Init
NEXT Next
CONSTRAINT C
CHECK_DEADLOCK FALSE
