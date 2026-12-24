---- MODULE replaced_by_builtin ----
\* The configuration replaces a constant and a definition by BOOLEAN and TRUE.
EXTENDS Naturals
CONSTANT Switch
VARIABLE pos
Begin == pos = 3
Move == pos' = pos
Tag == <<pos, pos>>
Open == pos > 9
====
CONSTANT Switch <- BOOLEAN
CONSTANT Open <- TRUE
INIT Begin
NEXT Move
INVARIANT Open
CHECK_DEADLOCK FALSE
