---- MODULE lower_nested_hash ----
\* A function of functions, whose rows (6 bits) are hashed once each for the
\* values they take, not at each state (specs/jit-dedup): a row's hash is
\* the row's, whichever row of whichever state holds it. A fingerprint that
\* took two rows for one, or one for two, would count another number of states.
\* lowered: none given up
EXTENDS Naturals
VARIABLES g
Init == g = [i \in 1 .. 3 |-> [j \in 1 .. 2 |-> 0]]
Next == \E i \in 1 .. 3, j \in 1 .. 2, v \in 0 .. 3 : g' = [g EXCEPT ![i][j] = v]
TypeOK == g \in [1 .. 3 -> [1 .. 2 -> 0 .. 3]]
====

INIT Init
NEXT Next
INVARIANT TypeOK
