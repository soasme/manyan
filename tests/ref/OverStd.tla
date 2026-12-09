---- MODULE OverStd ----
\* An override of Nat within a module that has it from Naturals: the
\* reference evaluates Nat itself, so it cannot say what the model is.
EXTENDS OverStdLib
VARIABLE x
Init == x = 3
Next == UNCHANGED x
Inv == InNat(x)
====
