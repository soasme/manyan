---- MODULE InvVarsBad ----
EXTENDS Naturals, TLAPS
VARIABLE x
vars == x
Init == x = 0
Next == x' = x - 1
Spec == Init /\ [][Next]_x
TypeOK == x \in Nat

\* The step says `vars` where Spec says `x`: the steps still read as an invariant.
\* x shrinks below 0, so the invariant is not kept.
\* open: T_12
THEOREM T == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_vars => TypeOK'
  BY DEF TypeOK, Next, vars
<1>. QED  BY <1>1, <1>2, PTL DEF Spec, vars
====
