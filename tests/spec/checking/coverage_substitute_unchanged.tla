---- MODULE coverage_substitute_unchanged ----
\* options: -coverage 1
\* UNCHANGED of a substituted variable counts nothing for the substitute
EXTENDS Naturals
VARIABLES a, b
---- MODULE One ----
VARIABLES v, w
Up == v < 3 /\ v' = v + 1 /\ UNCHANGED w
F == w' = 1 - w /\ UNCHANGED v
Nx == Up \/ F
====
I == INSTANCE One WITH v <- a, w <- b
Init == a = 0 /\ b = 0
Next == I!Nx
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
