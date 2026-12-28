---- MODULE Unghost ----
EXTENDS UnghostBase, UnghostLib, TLAPS
VARIABLE x

Init == x = 0
Next == x' = Double(x)
Spec == Init /\ [][Next]_x
Inv == x = 0

\* UnghostBase is reached twice, once through a module with no definitions
\* a LOCAL INSTANCE and a lemma cited here, as TLAPS's SequenceTheorems.
THEOREM Safe == Spec => []Inv
<1>1. Init => Inv
  BY DoubleZero DEF Init, Inv
<1>2. Inv /\ [Next]_x => Inv'
  BY DEF Inv, Next, Double
<1>. QED BY <1>1, <1>2, PTL DEF Spec
====
