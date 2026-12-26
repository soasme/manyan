---- MODULE action_property_on_excluded_state ----
\* An action property is checked on a step into a state a CONSTRAINT excludes.
EXTENDS Naturals
VARIABLE rung
Init == rung = 0
Next == rung < 6 /\ rung' = rung + 2
Low == rung < 3
Gentle == [][rung' # 4]_rung
====
INIT Init
NEXT Next
CONSTRAINT Low
PROPERTY Gentle
CHECK_DEADLOCK FALSE
