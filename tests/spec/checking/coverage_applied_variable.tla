\* -coverage counts a variable applied as a function, f[i], as it counts
\* the argument: TLC prints a line for each.
\* options: -coverage 60 -deadlock
---- MODULE coverage_applied_variable ----
EXTENDS Naturals
VARIABLE f, n
Wake(i) == f[i] /\ n' = (n + 1) % 3 /\ f' = f
Sleep(i) == f[i] /\ f' = [f EXCEPT ![i] = FALSE] /\ n' = n
Init == f \in [1..2 -> BOOLEAN] /\ n = 0
Next == \E i \in 1..2 : Wake(i) \/ Sleep(i)
====
INIT Init
NEXT Next
