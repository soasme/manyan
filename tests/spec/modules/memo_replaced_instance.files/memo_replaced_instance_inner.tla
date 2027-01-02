---- MODULE memo_replaced_instance_inner ----
EXTENDS Naturals, Sequences, FiniteSets
CONSTANTS Nodes, Limit
Paths == Cardinality({p \in Seq(Nodes) : Len(p) <= Limit})
Reach(S) == \A n \in S : \E p \in Seq(Nodes) : Len(p) = 1 /\ p[1] = n
Sizes == <<Cardinality({p \in Seq(Nodes) : Len(p) = 0}), Cardinality({p \in Seq(Nodes) : Len(p) = 1}), Cardinality({p \in Seq(Nodes) : Len(p) = 2}), Cardinality({p \in Seq(Nodes) : Len(p) = 3})>>
====
