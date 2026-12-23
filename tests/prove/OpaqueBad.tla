---- MODULE OpaqueBad ----
\* open: Typed_12
\* The same with `NoVal` of the state: opaque too, but `x` flips, so it is
\* another value after a step.
EXTENDS Naturals, TLAPS
VARIABLES x, y
NoVal == x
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
