---- MODULE AConstrEnabled ----
\* An action constraint with ENABLED: a step of B is searched past only
\* where A is not enabled, from 3 and on, so x never takes 20.
EXTENDS Naturals
VARIABLE x
A == x < 3 /\ x' = x + 1
B == x < 20 /\ x' = x + 10
Init == x = 0
Next == A \/ B
AConstr == x' < 10 \/ ~ENABLED A
Inv == x # 20
====
