\* -coverage counts a variable applied as a function, f[i], as it counts
\* the argument: TLC prints a line for each.
\* options: -coverage 60 -deadlock
---- MODULE coverage_applied_variable ----
EXTENDS Naturals
VARIABLE f, n
Wake == \E i \in 1..2 : f[i] /\ n' = (n + 1) % 3 /\ f' = f
Sleep == \E i \in 1..2 : f[i] /\ f' = [f EXCEPT ![i] = FALSE] /\ n' = n
Init == f \in [1..2 -> BOOLEAN] /\ n = 0
Next == Wake \/ Sleep
====
INIT Init
NEXT Next
