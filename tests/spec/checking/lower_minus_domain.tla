---- MODULE lower_minus_domain ----
\* A quantifier over S \ edges, edges a variable: over S, the elements not in
\* edges, in an action and in invariants, and the set S \ edges never made.
\* lowered: none given up
EXTENDS Naturals
VARIABLES edges, n
All == {1, 2, 3} \X {1, 2}
Init == edges = {} /\ n = 0
Next == \E e \in All \ edges : edges' = edges \cup {e} /\ n' = n + 1
Free == \A a, b \in All \ edges : a = b \/ a # b
Some == edges = All \/ \E e \in All \ edges : e \notin edges
TypeOK == edges \subseteq All /\ n \in 0 .. 6 /\ Free /\ Some
====

INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
