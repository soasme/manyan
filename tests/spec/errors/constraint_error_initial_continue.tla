---- MODULE constraint_error_initial_continue ----
\* options: -continue
\* An error in a CONSTRAINT on an initial state: with -continue too, TLC stops
\* there, the properties unchecked (#219).
EXTENDS Integers
VARIABLES x
C == x = "a"
P == []FALSE
Init == x \in {0, 1}
Next == x' = x
====
INIT Init
NEXT Next
CONSTRAINT C
PROPERTY P
