---- MODULE constraint_argument_primed ----
\* As constraint_argument_once, the argument reading a primed variable. (#843)
EXTENDS Naturals, TLC
VARIABLE n
ASSUME TLCSet(7, 0)
Next7 == CHOOSE w \in {TLCGet(7)} : TLCSet(7, TLCGet(7) + 1)
Same(v, k) == v >= 0 /\ k = k
Start == n = 0
Step == n < 2 /\ n' = n + 1
Gate == Same(n, IF n' > 0 THEN Next7 ELSE 0)
====
INIT Start
NEXT Step
ACTION_CONSTRAINT Gate
