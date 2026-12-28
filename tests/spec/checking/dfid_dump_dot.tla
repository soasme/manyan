---- MODULE dfid_dump_dot ----
\* options: -dfid 9 -workers 1 -dump dot,actionlabels out.dot
\* Under -dfid TLC writes every step each iteration takes, unlabelled, and
\* a state's label when it is new (#1369).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
