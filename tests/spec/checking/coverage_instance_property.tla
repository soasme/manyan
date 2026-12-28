\* options: -coverage 60 -deadlock
\* -coverage of properties reached through INSTANCE: as TLC, each of their
\* parts is headed by the INSTANCE statement's location.
---- MODULE coverage_instance_property ----
EXTENDS Naturals
VARIABLE n
Count == INSTANCE Counter WITH v <- n
Init == n = 0
Next == n < 3 /\ n' = n + 1
Follows == Count!Behaviour
====
INIT Init
NEXT Next
PROPERTY Follows
