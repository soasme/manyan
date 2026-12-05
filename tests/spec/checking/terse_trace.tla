---- MODULE terse_trace ----
\* -terse: a trace prints the values a state keeps as their definitions,
\* its initial state's too.
\* options: -terse
EXTENDS Naturals
VARIABLES f, g
Init == f = [i \in 1..3 |-> {i}] /\ g = SUBSET {1, 2}
Next == /\ f[1] = {1}
        /\ f' = [f EXCEPT ![1] = SUBSET (1..2), ![2] = {x \in 1..3 : x > 1}]
        /\ g' = [y \in {1, 2} |-> y + 1]
Inv == f[1] = {1}
====
INIT Init
NEXT Next
INVARIANT Inv
