---- MODULE instance_enabled_reused_tlc ----
\* TLC keeps the value a prime first had, through an instance, for ENABLED's
\* other successors: an argument or a LET read after knob' = 2 stays 2.
VARIABLES dial, peg
Dev == INSTANCE Selector WITH knob <- dial, pin <- peg
Begin == dial = 0 /\ peg = 0
Move == UNCHANGED <<dial, peg>>
Passed == ~Dev!Passed
Named == ~Dev!Named
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
INVARIANT Passed
INVARIANT Named
