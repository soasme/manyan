---- MODULE let_pure_once ----
\* #2121: a LET's name that prints is evaluated at each use, as TLC does, so
\* "q" prints twice a step; one that cannot is evaluated once, its value kept.
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Twice(v) == v + v
Next == LET p == x + 1
            q == IF PrintT("q") THEN x + 1 ELSE 0
        IN /\ Twice(p) = p + p
           /\ q > 0 /\ q > 0
           /\ x < 2 /\ x' = p
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
