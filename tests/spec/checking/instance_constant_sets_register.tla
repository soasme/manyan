---- MODULE instance_constant_sets_register ----
\* A constant I!D whose evaluation calls TLCSet is not kept: each use sets
\* the register, as TLC (#842).
EXTENDS Naturals, TLC
VARIABLE n
---- MODULE Base ----
CONSTANT K
Use == K
Set == TLCSet(7, 1)
====
CONSTANT K
J == INSTANCE Base
Mark == TLCSet(7, 1)
Start == n = 0 /\ TLCSet(7, 0)
Step == /\ TLCSet(7, 0) /\ J!Use /\ n < 2 /\ n' = n + TLCGet(7)
        /\ TLCSet(7, 0) /\ J!Set /\ TLCGet(7) = 1
Small == n < 2
====
INIT Start
NEXT Step
CONSTANT K <- Mark
INVARIANT Small
CHECK_DEADLOCK FALSE
