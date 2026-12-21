---- MODULE Chain ----
\* open:
\* A cycle 0 -> 1 -> 2 -> 0, A0 weakly fair and A1 strongly fair: from 0
\* or 1 it comes to 2, by WF1, SF1, transitivity and disjunction.
EXTENDS Naturals, TLAPS
VARIABLE x
vars == x
Init == x = 0
A0 == x = 0 /\ x' = 1
A1 == x = 1 /\ x' = 2
A2 == x = 2 /\ x' = 0
Next == A0 \/ A1 \/ A2
Spec == Init /\ [][Next]_vars /\ WF_vars(A0) /\ SF_vars(A1)
THEOREM Live == Spec => ((x = 0 \/ x = 1) ~> (x = 2))
<1>1. x = 0 /\ [Next]_vars => (x = 0)' \/ (x = 1)'
  BY DEF Next, A0, A1, A2, vars
<1>2. x = 0 /\ <<Next /\ A0>>_vars => (x = 1)'
  BY DEF Next, A0, A1, A2, vars
<1>3. x = 0 => ENABLED <<A0>>_vars
  BY DEF A0, vars
<1>4. Spec => ((x = 0) ~> (x = 1))
  BY <1>1, <1>2, <1>3 DEF Spec
<1>5. x = 1 /\ [Next]_vars => (x = 1)' \/ (x = 2)'
  BY DEF Next, A0, A1, A2, vars
<1>6. x = 1 /\ <<Next /\ A1>>_vars => (x = 2)'
  BY DEF Next, A0, A1, A2, vars
<1>7. x = 1 => ENABLED <<A1>>_vars
  BY DEF A1, vars
<1>8. Spec => ((x = 1) ~> ENABLED <<A1>>_vars)
  BY <1>7 DEF Spec
<1>9. Spec => ((x = 1) ~> (x = 2))
  BY <1>5, <1>6, <1>8 DEF Spec
<1>10. Spec => ((x = 0) ~> (x = 2))
  BY <1>4, <1>9 DEF Spec
<1> QED
  BY <1>10, <1>9 DEF Spec
====
