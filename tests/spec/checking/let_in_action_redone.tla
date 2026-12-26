---- MODULE let_in_action_redone ----
\* TLC binds nothing for a LET in an action: each use evaluates it. (#843)
EXTENDS Naturals, TLC
VARIABLE n
ASSUME TLCSet(7, 0)
Start == n = 0
Step == n = 0 /\ LET bump == TLCSet(7, TLCGet(7) + 1) IN n' = (IF bump /\ bump THEN 1 ELSE 2)
Few == TLCGet(7) < 2
====
INIT Start
NEXT Step
INVARIANT Few
CHECK_DEADLOCK FALSE
