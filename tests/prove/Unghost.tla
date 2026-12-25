---- MODULE Unghost ----
EXTENDS UnghostBase, UnghostLib, TLAPS
VARIABLE x

Init == x = 0
Next == x' = Double(x)
Spec == Init /\ [][Next]_x
Inv == x = 0

\* UnghostBase is reached twice, once through a module with no definitions
\* of its own and a LOCAL INSTANCE, as TLAPS's SequenceTheorems is.
THEOREM Safe == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv
<1>2. Inv /\ [Next]_x => Inv'
  BY DEF Inv, Next, Double
<1>. QED BY <1>1, <1>2, PTL DEF Spec
====
