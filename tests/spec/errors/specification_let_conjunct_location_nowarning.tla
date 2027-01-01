---- MODULE specification_let_conjunct_location_nowarning ----
\* options: -nowarning
\* TLC takes a specification's LET apart: a conjunct that is no Boolean is
\* located at the part in it. (#861)
EXTENDS Integers
VARIABLE dial
Pass(v) == v
Size == 10 - 2
Live == dial = 7 /\ [][UNCHANGED dial]_dial /\ LET size == 10 - 1
  s2 == size IN s2
====
SPECIFICATION Live
