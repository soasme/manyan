---- MODULE InvOpBad ----
EXTENDS Naturals, TLAPS
VARIABLE x

Double(n) == n + n
Zero(n) == n = 0
Small(n) == Zero(Double(n))
Inv == Small(x)
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x

\* x grows, so the invariant is not kept.
\* open: Safe_12
THEOREM Safe == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv, Small, Zero, Double
<1>2. Inv /\ [Next]_x => Inv'
  BY DEF Inv, Small, Zero, Double, Next
<1>. QED BY <1>1, <1>2, PTL DEF Spec
====
