---- MODULE InstanceParams ----
\* A variable substituted in an instance with parameters, I(m)!c, is
\* given its value through the substitution, initially and in a step.
EXTENDS Naturals
VARIABLES a, b
I(m) == INSTANCE Tick WITH Max <- m, c <- b
Init == a = 0 /\ I(3)!Init
Next == a' = 1 - a /\ I(3)!Next
====
