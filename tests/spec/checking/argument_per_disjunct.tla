---- MODULE argument_per_disjunct ----
\* An argument in an action is evaluated again where the primed
\* variables have other values, as in the next disjunct. (#843)
EXTENDS Naturals, TLC
VARIABLES n, m
Pick(v) == \/ n' = 1 /\ m' = v
           \/ n' = 2 /\ m' = v
Start == n = 0 /\ m = 0
Step == n = 0 /\ Pick(IF PrintT("forced") THEN 4 ELSE 0)
====
INIT Start
NEXT Step
