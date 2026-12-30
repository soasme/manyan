---- MODULE InstStdConst ----
\* The constant operator Cardinality(_) is this module's own, given by the
\* configuration: InstStdConstN's Cardinality is FiniteSets', as in Paxos
\* instancing a module that counts with it.
EXTENDS Naturals
CONSTANT Cardinality(_)
VARIABLE x
Count(S) == 5
I == INSTANCE InstStdConstN WITH c <- {1, 2, Cardinality({7})}
Init == x = I!F /\ Cardinality({1}) = 5
Next == x' = x
Inv == x = 3 /\ Cardinality({1, 2}) = 5
Bad == x = 5
====
