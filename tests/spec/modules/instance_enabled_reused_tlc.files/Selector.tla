---- MODULE Selector ----
EXTENDS Naturals
VARIABLES knob, pin
High(x) == knob' \in {2, 8} /\ x >= 5
Passed == ENABLED High(knob')
Named == ENABLED (LET aim == knob' IN knob' \in {2, 8} /\ aim >= 5)
====
