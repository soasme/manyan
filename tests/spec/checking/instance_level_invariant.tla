---- MODULE instance_level_invariant ----
\* TLCGet, though only an unnamed INSTANCE brings it, reads the state (#1080).
EXTENDS Naturals
VARIABLE x
INSTANCE instance_level_invariant_base
C == TLCGet("level") < 3
====
INIT Init
NEXT Next
INVARIANT C
CHECK_DEADLOCK FALSE
