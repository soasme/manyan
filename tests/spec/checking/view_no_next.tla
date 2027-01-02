---- MODULE view_no_next ----
\* A configuration with no next-state relation and a VIEW ends as without
\* the VIEW: on the configuration's unknown keyword.
\* options: -deadlock -view -difftrace -dump dot states
EXTENDS Naturals
VARIABLES x, steps
Init == x = 0 /\ steps = 0
Next == x' = (x + 1) % 3 /\ steps' = steps + 1
V == x
====
INIT Init
difftrace Next
VIEW V
