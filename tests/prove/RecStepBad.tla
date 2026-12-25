---- MODULE RecStepBad ----
\* open: Typed_12
\* RecStep setting the field outside its set: `TypeOK /\ [Next]_r => TypeOK'` is false.
EXTENDS Naturals, TLAPS
VARIABLE r
TypeOK == r \in [a : {0, 1}, b : {0, 1}]
Init == r = [a |-> 0, b |-> 0]
Next == r' = [r EXCEPT !.a = 2]
Spec == Init /\ [][Next]_r
THEOREM Typed == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_r => TypeOK'
  BY DEF TypeOK, Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
====
