---- MODULE replaced_by_constant_view ----
\* VIEW names a definition the configuration replaces by a constant.
EXTENDS Naturals
CONSTANT Switch
VARIABLE pos
Begin == pos = 3
Move == pos' = pos
Tag == <<pos, pos>>
Open == pos > 9
====
CONSTANT Switch = "same"
CONSTANT Tag <- Switch
INIT Begin
NEXT Move
VIEW Tag
CHECK_DEADLOCK FALSE
