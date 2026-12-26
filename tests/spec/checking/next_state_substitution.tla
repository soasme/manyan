---- MODULE next_state_substitution ----
\* SANY's level of n * n' is 0, by Naturals' a*b == TRUE: what substitutes it reads
\* the next state all the same, and is evaluated for each successor (#1174).
EXTENDS Naturals
VARIABLE n
I == INSTANCE Inner WITH C <- n + n * n'
Init == n = 0
Next == \E i \in 1..2 : n < 3 /\ n' = n + i
Spec == Init /\ [][Next]_n
Below == LET RECURSIVE R(_)
             R(k) == IF k = 0 THEN I!R(1) < 4 ELSE R(k - 1)
         IN R(1)
====
SPECIFICATION Spec
ACTION_CONSTRAINT Below
CHECK_DEADLOCK FALSE
