---- MODULE GossipBranchBad ----
\* open: TypeCorrect_12
\* GossipBranch with a node where the smaller of two stood: the counters leave Nat.
EXTENDS Naturals, TLAPS
CONSTANT Node
VARIABLE counter
vars == counter
TypeOK == counter \in [Node -> Nat]
Init == counter = [n \in Node |-> 0]
Gossip(n, o) == counter' = [counter EXCEPT ![o] = IF counter[n] > counter[o] THEN counter[n] ELSE n]
Next == \E n, o \in Node : Gossip(n, o)
Spec == Init /\ [][Next]_vars
THEOREM TypeCorrect == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_vars => TypeOK'
  BY DEF TypeOK, Next, Gossip, vars
<1> QED
  BY <1>1, <1>2, PTL DEF Spec, vars
====
