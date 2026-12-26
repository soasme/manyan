---- MODULE constraint_argument_once ----
\* In an ACTION_CONSTRAINT an argument is evaluated once a step. (#843)
EXTENDS Naturals, TLC
VARIABLE n
Both(a) == a >= 0 /\ a >= 0
Start == n = 0
Step == n < 2 /\ n' = n + 1
Gate == Both(IF PrintT(<<"gate", n'>>) THEN n' ELSE 0)
====
INIT Start
NEXT Step
ACTION_CONSTRAINT Gate
