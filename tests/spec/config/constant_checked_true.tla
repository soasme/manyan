---- MODULE constant_checked_true ----
\* A constant that is TRUE, named as a property, an invariant and a constraint.
EXTENDS Naturals
CONSTANT Switch
VARIABLE pos
Begin == pos = 3
Move == pos' = pos
Tag == <<pos, pos>>
Open == pos > 9
====
CONSTANT Switch = TRUE
INIT Begin
NEXT Move
PROPERTY Switch
INVARIANT Switch
CONSTRAINT Switch
CHECK_DEADLOCK FALSE
