---- MODULE lower_fcn_wide ----
\* A row of 300 slots set to a function constructor: written slot by slot
\* however many slots it has, none of it the checker's.
\* lowered: none given up
EXTENDS Naturals
VARIABLE rows
Cols == 1 .. 300
Flip(s) == [t \in Cols |-> 1 - rows[s][t]]
Init == rows = [s \in 1 .. 2 |-> [t \in Cols |-> 0]]
Next == \E s \in 1 .. 2 : rows' = [rows EXCEPT ![s] = Flip(s)]
TypeOK == rows \in [1 .. 2 -> [Cols -> 0 .. 1]]
====

INIT Init
NEXT Next
INVARIANT TypeOK
