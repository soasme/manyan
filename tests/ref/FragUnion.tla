---- MODULE FragUnion ----
\* UNION of a set expression (SetE.unionSet): of SUBSET S, of a definition's set,
\* of a set operator's result. Outside holds a function over Nat: not of the fragment, but a set with an
\* element, which `#` finds apart from {}. Gap has a set with none among its sets: left open.
EXTENDS Naturals
VARIABLE n
Groups == {{1, 2}, {3}}
Init == n = 1
Next == n < 3 /\ n' = n + 1
OfSubset == UNION SUBSET {n} = {n}
OfDef == UNION Groups = {1, 2, 3}
OfUnion == UNION (Groups \cup {{n}}) = {1, 2, 3}
Outside == UNION {{[i \in Nat |-> i]}} # {}
Flip == {} # UNION {{[i \in Nat |-> i]}}
Equal == (UNION {{[i \in Nat |-> i]}} = {}) = FALSE
OfSets == UNION {{Nat, {n}}} # {}
Gap == UNION {{}, {[i \in Nat |-> i]}} # {}
====
