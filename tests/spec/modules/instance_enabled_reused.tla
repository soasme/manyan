---- MODULE instance_enabled_reused ----
\* options: -strict
\* semantics: ENABLED A holds if some state is an A successor (16.2.6): here knob' = 8 is one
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
