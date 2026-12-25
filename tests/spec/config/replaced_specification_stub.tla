---- MODULE replaced_specification_stub ----
\* SPECIFICATION names an operator that the module leaves TRUE, for the
\* configuration to replace.
EXTENDS Naturals
VARIABLE count
Hole == TRUE
Real == count = 0 /\ [][count' = (count + 1) % 3]_count
====
CONSTANT Hole <- Real
SPECIFICATION Hole
