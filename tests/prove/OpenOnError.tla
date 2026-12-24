---- MODULE OpenOnError ----
\* open: Stays_qed Stays_spec
\* The invariant calls an operator with a parameter, which INV1 here does not
\* cover: the two proofs that decide it fail, and the file still builds.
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
