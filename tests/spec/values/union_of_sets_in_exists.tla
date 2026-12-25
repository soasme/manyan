\* The same union as the bound of \E, and nested: each element in two of its
\* parts is generated once for each.
---- MODULE union_of_sets_in_exists ----
EXTENDS Naturals
VARIABLE x
Begin == x \in ([a : {1, 2}] \cup [a : {2}]) \cup [a : {1}]
Move == \E v \in [a : {1}] \cup [a : {1}] : x' = v
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
