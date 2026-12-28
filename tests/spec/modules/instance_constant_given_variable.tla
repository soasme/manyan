---- MODULE instance_constant_given_variable ----
\* A variable given for an instance's parameter, which stands for a constant of
\* the instantiated module: SANY's level error where the action is taken.
EXTENDS Naturals
VARIABLES wheel, gear
Drive(t) == INSTANCE Crank WITH teeth <- t, angle <- wheel
Init == wheel = 0 /\ gear = 1
Next == Drive(gear)!Turn /\ UNCHANGED gear
====
INIT Init
NEXT Next
