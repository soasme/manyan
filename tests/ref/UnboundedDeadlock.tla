---- MODULE UnboundedDeadlock ----
\* An endless branch beside a deadlock at depth 2.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ y = 0 /\ x' = x + 1 /\ y' = y
        \/ x = 0 /\ y = 0 /\ y' = 1 /\ x' = x
====
