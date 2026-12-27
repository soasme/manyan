---- MODULE PtlBoxBad ----
EXTENDS Naturals, TLAPS
VARIABLE x
TypeOK == x \in Nat
Small == x >= 0
Spec == [](TypeOK /\ Small)

\* Small gives no x > 5: the step is not proved, so Now is not.
\* open: Now_11
THEOREM Now == Spec => x > 5
<1>1. TypeOK /\ Small => x > 5
  BY DEF TypeOK
<1>. QED  BY <1>1, PTL DEF Spec
====
