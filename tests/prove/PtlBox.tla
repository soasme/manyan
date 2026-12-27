---- MODULE PtlBox ----
EXTENDS Naturals, TLAPS
VARIABLE x
TypeOK == x \in Nat
Small == x >= 0
Spec == [](TypeOK /\ Small)

\* PTL, of a `[]P` that the specification has: P holds now.
THEOREM Now == Spec => \E m \in Nat : x = m
<1>1. TypeOK /\ Small => \E m \in Nat : x = m
  BY DEF TypeOK
<1>. QED  BY <1>1, PTL DEF Spec
====
