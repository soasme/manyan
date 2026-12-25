---- MODULE UnghostBad ----
EXTENDS UnghostBase, UnghostLib, TLAPS
VARIABLE x

Init == x = 0
Next == x' = Double(x) + 1
Spec == Init /\ [][Next]_x
Inv == x = 0

\* x leaves 0, so the invariant is not kept.
\* open: Safe_12
THEOREM Safe == Spec => []Inv
<1>1. Init => Inv
  BY DoubleZero DEF Init, Inv
<1>2. Inv /\ [Next]_x => Inv'
  BY DEF Inv, Next, Double
<1>. QED BY <1>1, <1>2, PTL DEF Spec
====
