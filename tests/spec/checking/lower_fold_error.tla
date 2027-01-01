---- MODULE lower_fold_error ----
\* -comp computes Evens(N) once as it lowers; Bad(N), an error, it leaves
\* to run where the engine would, behind the guard: the engine's report.
EXTENDS Integers, FiniteSets
VARIABLE x
N == 4
Evens(a) == Cardinality({i \in 1 .. a : i % 2 = 0})
Bad(a) == CHOOSE m \in 1 .. a : m > 10
Init == x = 0
Next == x' = IF x < 5 THEN (x + Evens(N)) % 7 ELSE Bad(N)
TypeOK == x \in 0 .. 6
====

INIT Init
NEXT Next
INVARIANT TypeOK
