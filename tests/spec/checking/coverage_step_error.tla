---- MODULE coverage_step_error ----
\* -coverage when a step fails to evaluate: exit 255 as without it, not 75 (#2016); the states before it count.
\* options: -coverage 1 -workers 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ x \in STRING
Live == <>(x = 5)
View == x
====
INIT Init
NEXT Next
PROPERTY Live
VIEW View
