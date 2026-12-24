---- MODULE replaced_by_constant_next ----
\* NEXT names a definition the configuration replaces by a constant.
EXTENDS Naturals
CONSTANT Switch
VARIABLE pos
Begin == pos = 3
Move == pos' = pos
Tag == <<pos, pos>>
Open == pos > 9
====
CONSTANT Switch = TRUE
CONSTANT Move <- Switch
INIT Begin
NEXT Move
