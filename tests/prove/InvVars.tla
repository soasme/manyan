---- MODULE InvVars ----
\* open:
\* The property's subscript is `x`, the steps' `vars == x`: the steps read
\* `[Next]_vars`, the property `[Next]_x`.
EXTENDS Naturals, TLAPS
VARIABLE x
vars == x
Init == x = 0
Next == x' = 0 \/ x' = 1
Spec == Init /\ [][Next]_x
Small == x \in {0, 1}
THEOREM Stays == Spec => []Small
<1>1. Init => Small
  BY DEF Init, Small
<1>2. Small /\ [Next]_vars => Small'
  BY DEF Small, Next, vars
<1> QED
  BY <1>1, <1>2, PTL DEF Spec, vars
====
