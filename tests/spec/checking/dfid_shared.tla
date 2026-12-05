---- MODULE dfid_shared ----
\* -dfid: states reached on several paths are expanded each time an
\* iteration meets them below the depth it found them at.
\* options: -dfid 10 -deadlock -workers 1
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x < 2 /\ x' = x + 1 /\ y' = y
        \/ y < 2 /\ y' = y + 1 /\ x' = x
====
INIT Init
NEXT Next
