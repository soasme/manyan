---- MODULE InstDef ----
\* open:
\* A refinement where the instance's variable is a definition here, so
\* `[C!Next]_low` has a defined name for its subscript.
EXTENDS Naturals, TLAPS
VARIABLE s
low == s
C == INSTANCE InstDefBase
Init == s = 0
Next == s' = 1
Spec == Init /\ [][Next]_s
Inv == s \in {0, 1, 2}
Refined == C!Spec
THEOREM Refines == Spec => C!Spec
<1>1. Init => C!Init
  BY DEF Init, C!Init, low
<1>2. Init => Inv
  BY DEF Init, Inv
<1>3. Inv /\ [Next]_s => Inv'
  BY DEF Inv, Next
<1>4. Inv /\ [Next]_s => [C!Next]_low
  BY DEF Inv, Next, C!Next, low
<1> QED
  BY <1>1, <1>2, <1>3, <1>4, PTL DEF Spec, C!Spec
====
