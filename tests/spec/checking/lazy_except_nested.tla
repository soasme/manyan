---- MODULE lazy_except_nested ----
\* tlaplus#1515: a nested EXCEPT on a lazy function, applied in an action.
EXTENDS Naturals
VARIABLE pc
F == [[i \in UNION {1..2} |-> [j \in UNION {1..2} |-> FALSE]] EXCEPT ![2][2] = TRUE]
Init == pc = 0
Next == pc = 0 /\ F[2][2] /\ pc' = 1
Inv == pc # 1
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
