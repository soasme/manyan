---- MODULE alias_conditional_print ----
\* A condition of an IF in the ALIAS prints once a state, as TLC.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x < 1
A == IF PrintT("cond") /\ x > 0 THEN [a |-> x] ELSE [a |-> 0]
====
INIT Init
NEXT Next
INVARIANT Inv
ALIAS A
