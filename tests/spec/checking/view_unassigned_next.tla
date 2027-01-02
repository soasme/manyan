---- MODULE view_unassigned_next ----
\* A next-state relation that assigns no variable leaves both unassigned: as
\* without a VIEW, the VIEW is not evaluated on the successor.
EXTENDS Naturals
VARIABLES x, steps
Init == x = 0 /\ steps = 0
V == x
====
INIT Init
NEXT Init
VIEW V
