---- MODULE apply_fcndef_const ----
\* A function definition of constants applied in actions, as a value found
\* once; applied outside its domain, the error reported.
EXTENDS Naturals
CONSTANT Procs
VARIABLE at
Host[p \in Procs] == CHOOSE n \in 1..3 : n = (p % 3) + 1
Init == at = [p \in Procs |-> 0]
Next == \E p \in Procs : at[p] < 2 /\ at' = [at EXCEPT ![p] = at[p] + Host[p]]
Inv == \A p \in Procs : at[p] < 2 \/ Host[at[p] + 10] > 0
====
CONSTANT Procs = {1, 2}
INIT Init
NEXT Next
INVARIANT Inv
