---- MODULE instance_specification_label ----
\* The specification of an instance with a parameter: a step of its unnamed
\* action is an Action, with no argument.
EXTENDS Naturals
VARIABLE level
Car(step) == INSTANCE Lift WITH rise <- step, floor <- level
Spec == Car(3)!Climbs
Low == level < 5
====
SPECIFICATION Spec
INVARIANT Low
