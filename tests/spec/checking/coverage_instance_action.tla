\* options: -coverage 60 -deadlock
\* -coverage of actions reached through INSTANCE: as TLC, each is named
\* I!A and placed at the name of the INSTANCE statement, and of two at one
\* place the first is listed.
---- MODULE coverage_instance_action ----
EXTENDS Naturals
VARIABLE n
Count == INSTANCE Counter WITH v <- n
Also == INSTANCE Counter WITH v <- n
Init == n = 0
Next == \/ Count!Grow
        \/ Count!Same
        \/ Also!Same
====
INIT Init
NEXT Next
