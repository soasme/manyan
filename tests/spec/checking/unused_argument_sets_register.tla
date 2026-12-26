---- MODULE unused_argument_sets_register ----
\* An action operator's unused argument sets no register as TLC starts and
\* splits the actions (#844).
EXTENDS Naturals, TLC
VARIABLE n
ASSUME TLCSet(7, 0)
Act(unused) == n' = 1
Start == n = 0
Step == Act(TLCSet(7, 1))
Seen == n = 0 \/ TLCGet(7) = 1
====
INIT Start
NEXT Step
INVARIANT Seen
