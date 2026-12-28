---- MODULE instance_quantified_constant ----
\* The whole specification of a quantified instance as a property: the instance
\* with the lowest constant forbids the last step.
EXTENDS Naturals
VARIABLE degrees
Pot(limit) == INSTANCE Kettle WITH Boil <- limit, heat <- degrees
Start == degrees = 20
Heat == degrees < 100 /\ degrees' = degrees + 40
Run == Start /\ [][Heat]_degrees /\ WF_degrees(Heat)
AllPots == \A limit \in {100, 101, 60} : Pot(limit)!Life
====
SPECIFICATION Run
PROPERTY AllPots
CHECK_DEADLOCK FALSE
