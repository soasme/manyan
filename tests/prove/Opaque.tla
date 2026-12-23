---- MODULE Opaque ----
\* open:
\* A constant no `DEF` names stays opaque, and means the same before a step
\* and after it.
EXTENDS Naturals, TLAPS
VARIABLES x, y
NoVal == CHOOSE v : v \notin {0, 1}
Init == x = 2 /\ y = NoVal
Next == x' = 5 - x /\ UNCHANGED y
TypeOK == y \in {0, 1} \union {NoVal}
Spec == Init /\ [][Next]_<<x, y>>
THEOREM Typed == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_<<x, y>> => TypeOK'
  BY DEF TypeOK, Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
====
