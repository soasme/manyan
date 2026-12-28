---- MODULE Meter ----
EXTENDS Integers
VARIABLE reading
Behaviour == reading = -2 /\ [][(reading \in Int) /\ reading' = reading + 1]_reading
====
