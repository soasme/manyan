---- MODULE apalache_hints ----
\* Skolem, Expand and ConstCardinality are their argument.
EXTENDS Naturals, FiniteSets, Apalache
VARIABLE s
Init == s \in SUBSET {1, 2, 3}
Next == UNCHANGED s
Inv == /\ Skolem(\E x \in s : x = 1) = (1 \in s)
       /\ Expand(SUBSET {1, 2}) = {{}, {1}, {2}, {1, 2}}
       /\ Expand(s) = s
       /\ ConstCardinality(Cardinality(s) >= 2) = (Cardinality(s) >= 2)
====
INIT Init
NEXT Next
INVARIANT Inv
