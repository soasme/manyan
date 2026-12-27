---- MODULE GossipBranchBad ----
\* open: Safe_12 Grows_qed
\* unread: Grows
\* GossipBranch with an increment of another node's row: the counters stay typed and growing, not safe.
EXTENDS Naturals, TLAPS
CONSTANT Node
VARIABLE counter
vars == counter
TypeOK == counter \in [Node -> [Node -> Nat]]
Safety == \A n, o \in Node : counter[n][n] >= counter[o][n]
Monotonic == \A n, o \in Node : counter'[n][o] >= counter[n][o]
Init == counter = [n \in Node |-> [o \in Node |-> 0]]
Increment(n) == \E o \in Node : counter' = [counter EXCEPT ![o][n] = @ + 1]
Gossip(n, o) ==
  LET Max(a, b) == IF a > b THEN a ELSE b IN
  counter' = [counter EXCEPT ![o] = [v \in Node |-> Max(counter[n][v], counter[o][v])]]
Next == \/ \E n \in Node : Increment(n)
        \/ \E n, o \in Node : Gossip(n, o)
Spec == Init /\ [][Next]_vars
THEOREM TypeCorrect == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_vars => TypeOK'
  BY DEF TypeOK, Next, Increment, Gossip, vars
<1> QED
  BY <1>1, <1>2, PTL DEF Spec, vars
THEOREM Safe == Spec => [](TypeOK /\ Safety)
<1>1. Init => TypeOK /\ Safety
  BY DEF Init, TypeOK, Safety
<1>2. TypeOK /\ Safety /\ [Next]_vars => (TypeOK /\ Safety)'
  BY DEF TypeOK, Safety, Next, Increment, Gossip, vars
<1> QED
  BY <1>1, <1>2, PTL DEF Spec, vars
THEOREM Grows == Spec => [][Monotonic]_vars
<1>1. TypeOK /\ [Next]_vars => [Monotonic]_vars
  BY DEF TypeOK, Next, Increment, Gossip, vars, Monotonic
<1> QED
  BY <1>1, TypeCorrect, PTL DEF Spec, vars
====
