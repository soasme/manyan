\* A union of sets of records TLC keeps as their definitions: x' \in S \cup T
\* takes the elements of S, then T's, one in both twice, as TLC generates them.
---- MODULE union_of_record_sets ----
EXTENDS Naturals
VARIABLE cell
Begin == cell \in [hue : {"r"}, n : 1..2] \cup [hue : {"r", "g"}, n : {2}]
Move == cell' \in [hue : {"g"}, n : {1}] \cup [hue : {"g", "r"}, n : {1}]
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
