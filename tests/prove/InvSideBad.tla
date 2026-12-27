---- MODULE InvSideBad ----
EXTENDS Naturals, TLAPS
VARIABLE x
vars == x
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x
TypeOK == x \in Nat
Small == x < 5

THEOREM TypeCorrect == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_vars => TypeOK'
  BY DEF TypeOK, Next, vars
<1>. QED  BY <1>1, <1>2, PTL DEF Spec, vars

\* Small is not kept by Next, even given TypeOK.
\* open: Safe_12
THEOREM Safe == Spec => []Small
<1>1. Init => Small
  BY DEF Init, Small
<1>2. TypeOK /\ Small /\ [Next]_vars => Small'
  BY DEF TypeOK, Small, Next, vars
<1>. QED  BY <1>1, <1>2, TypeCorrect, PTL DEF Spec, vars
====
