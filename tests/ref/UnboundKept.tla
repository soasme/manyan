---- MODULE UnboundKept ----
\* c is no constant, variable or definition: UNCHANGED c has no value, not
\* TRUE as of a constant. As SANY, manyan-sem refuses the module.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x /\ UNCHANGED c
====
