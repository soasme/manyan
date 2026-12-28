---- MODULE ExceptPath ----
\* open:
\* A function of functions kept in its set through `![a][b]`.
EXTENDS Naturals, TLAPS
VARIABLE f
TypeOK == f \in [{0, 1} -> [{0, 1} -> {0, 1}]]
Init == f = [a \in {0, 1} |-> [b \in {0, 1} |-> 0]]
Next == f' = [f EXCEPT ![0][1] = 1]
Spec == Init /\ [][Next]_f
THEOREM Typed == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_f => TypeOK'
  BY DEF TypeOK, Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
====
