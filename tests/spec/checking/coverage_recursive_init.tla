---- MODULE coverage_recursive_init ----
\* options: -coverage 1
\* A recursive call in Init has its own line, as TLC
EXTENDS Naturals
VARIABLES x, y
RECURSIVE Down(_, _), Zero(_)
Down(v, n) == IF n = 0 THEN v = 0 ELSE Down(v, n - 1)
Zero(n) == IF n = 0 THEN y = 0 ELSE Zero(n - 1)
Init == Down(x, 1) /\ Zero(2)
Next == UNCHANGED <<x, y>>
====
INIT Init
NEXT Next
