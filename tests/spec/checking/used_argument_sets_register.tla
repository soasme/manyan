---- MODULE used_argument_sets_register ----
\* An argument that sets a register sets it as the action is walked, not as
\* TLC starts (#844).
EXTENDS Naturals, TLC
VARIABLE n
ASSUME TLCSet(7, 0)
Act(u) == u /\ n' = 1
Start == n = 0
Step == Act(TLCSet(7, 1))
Seen == PrintT(<<"got", n, TLCGet(7)>>)
====
INIT Start
NEXT Step
INVARIANT Seen
