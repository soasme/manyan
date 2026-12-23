---- MODULE InvParam ----
\* open:
\* An invariant that reads a state through an operator with a parameter:
\* `Small(x)`, as Paxos's `Inv` reads `VotedFor(a, b, v)`.
EXTENDS Naturals, TLAPS
VARIABLE x
Init == x = 0
Next == x' = 0 \/ x' = 1
Spec == Init /\ [][Next]_x
Small(y) == y \in {0, 1}
Inv == Small(x)
THEOREM Stays == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv, Small
<1>2. Inv /\ [Next]_x => Inv'
  BY DEF Inv, Small, Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
====
