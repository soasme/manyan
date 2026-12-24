---- MODULE constant_checked_false ----
\* A constant that is FALSE, named as a property.
EXTENDS Naturals
CONSTANT Switch
VARIABLE pos
Begin == pos = 3
Move == pos' = pos
Tag == <<pos, pos>>
Open == pos > 9
====
CONSTANT Switch = FALSE
INIT Begin
NEXT Move
PROPERTY Switch
CHECK_DEADLOCK FALSE
