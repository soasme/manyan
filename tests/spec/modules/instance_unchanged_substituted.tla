---- MODULE instance_unchanged_substituted ----
\* UNCHANGED of an instanced module's definition of a variable, named or not,
\* keeps the variable substituted for the module's own.
EXTENDS Naturals
VARIABLES level, light, turns
INSTANCE Gauge WITH needle <- level, lamp <- light
Dash == INSTANCE Gauge WITH needle <- level, lamp <- light
Start == level \in {3, 7} /\ light = 0 /\ turns = 0
Direct == turns' = 1 /\ UNCHANGED one /\ light' = 1
Chained == turns' = 2 /\ UNCHANGED face /\ light' = 2
Named == turns' = 3 /\ UNCHANGED <<Dash!face, light>>
Assigned == turns' = 4 /\ level' = level /\ light' = light /\ UNCHANGED pair
Step == turns = 0 /\ (Direct \/ Chained \/ Named \/ Assigned)
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
