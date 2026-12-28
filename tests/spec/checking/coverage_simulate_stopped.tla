---- MODULE coverage_simulate_stopped ----
\* options: -coverage 1 -simulate num=1
\* Simulating, as TLC, -coverage counts neither the conjuncts of the step
\* that violates an invariant nor its action
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 5 /\ x' = x + 1
Inv == x < 3
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Inv
