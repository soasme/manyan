---- MODULE invariant_and_action_property_one_step ----
\* One step breaks an action property and reaches a state where the invariant
\* fails to evaluate.
EXTENDS Naturals
VARIABLE floor
Init == floor = 1
Next == floor < 5 /\ floor' = floor + 1
Fine == IF floor = 3 THEN floor \in floor ELSE TRUE
Skips == [][floor' # 3]_floor
====
INIT Init
NEXT Next
INVARIANT Fine
PROPERTY Skips
CHECK_DEADLOCK FALSE
