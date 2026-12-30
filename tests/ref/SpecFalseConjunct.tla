---- MODULE SpecFalseConjunct ----
\* #550: a SPECIFICATION is split at /\ before it is read, as TLC does: F, a conjunct of
\* constant FALSE (an empty \E), is fairness and leaves the others their states.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
F == \E i \in {} : WF_x(Next)
Spec == Init /\ [][Next]_x /\ F
OK == []<>(x = 0)
====
