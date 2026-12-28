---- MODULE subscript_warned_before_false_conjunct ----
\* TLC warns of a subscript before a later conjunct is its error. (#864)
EXTENDS Naturals
VARIABLE v
R(k) == INSTANCE Sub
Start == R(3)!Init
Stays == [][R(3)!Step]_<<v, 0>>
No == 1 > 2
Whole == R(3)!Spec /\ No
====
SPECIFICATION Whole
