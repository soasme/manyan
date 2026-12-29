---- MODULE SetVal ----
\* UNION of a set expression (a definition, SUBSET S, a \cup b), and a set
\* operator where a value is needed: an element of a tuple, a field of a
\* record, a value of a function.
EXTENDS Naturals
VARIABLE n
Nodes == 1 .. 3
Nbrs(k) == {j \in Nodes : j # k}
Groups == {{1, 2}, {3}}
Init == n = 1
Next == n < 3 /\ n' = n + 1
UnionDef == UNION (Groups \cup {{4}}) = 1 .. 4
UnionSubset == UNION SUBSET {n} = {n}
UnionName == UNION Groups = Nodes
Tuple == <<Nbrs(n)>>[1] = Nodes \ {n}
Fun == [k \in Nodes |-> Nbrs(k)][n] = Nodes \ {n}
TupleSubset == <<SUBSET {n}>>[1] = SUBSET {n}
FunSubset == [k \in Nodes |-> {k} \cup {n}][n] = {n}
Rec == [a |-> Nbrs(n), b |-> Groups].a = Nodes \ {n}
====
