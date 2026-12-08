---- MODULE enabled_case_guard ----
\* (apalache-bmc-019) ENABLED in the guards of a CASE without OTHER, in an
\* operator an invariant applies: each state takes the arm its successor
\* enables; FALSE /\ L is violated once x = 1.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
L == CASE ENABLED (Next /\ x' = 1) -> 0
       [] ENABLED (Next /\ x' = 0) -> 1
Inv == L = x
Never == x = 0 \/ (FALSE /\ L = 0)
====
INIT Init
NEXT Next
INVARIANT Inv
INVARIANT Never
