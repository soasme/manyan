---- MODULE prime_argument_redone ----
\* A primed expression evaluates an argument at each use. (#843)
EXTENDS Naturals, TLC
VARIABLES here, there
Twin(v) == {v, v + 10}
Boot == here = 0 /\ there = {} /\ TLCSet(4, 0)
Move == /\ here = 0
        /\ here' = 3
        /\ there' = Twin(IF TLCSet(4, TLCGet(4) + 1) THEN here ELSE 0)'
Once == here = 0 \/ TLCGet(4) < 2
====
INIT Boot
NEXT Move
INVARIANT Once
CHECK_DEADLOCK FALSE
