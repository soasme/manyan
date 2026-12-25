---- MODULE instance_level_read ----
\* An instance replaces its variable by a number, but what reads TLCGet is
\* still no constant: it is read again at each state.
EXTENDS Naturals, TLC
VARIABLE step
P == INSTANCE Probe WITH mark <- 1
Here == P!Deeper
Zero == step = 0
Up == step < 2 /\ step' = step + 1
Shallow == Here < 3
====
INIT Zero
NEXT Up
INVARIANT Shallow
CHECK_DEADLOCK FALSE
