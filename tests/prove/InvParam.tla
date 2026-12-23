---- MODULE InvParam ----
\* open: Stays_qed
\* The invariant calls an operator with a parameter, which INV1 here does not
\* cover: the QED stays open, and the file builds.
EXTENDS Naturals, TLAPS
VARIABLE x
Is(n) == x = n
Init == x = 0
Next == x' = 0
Spec == Init /\ [][Next]_x
I == Is(0)
THEOREM Stays == Spec => []I
<1>1. Init => I
  BY DEF Init, I, Is
<1>2. I /\ [Next]_x => I'
  BY DEF I, Is, Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
====
