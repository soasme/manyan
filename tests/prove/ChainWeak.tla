---- MODULE ChainWeak ----
\* open: Live_19
\* Chain without fairness on A1: x may stay at 1 for ever, so SF1 does
\* not apply to <1>9; the rest of the chain still holds.
EXTENDS Naturals, TLAPS
VARIABLE x
vars == x
Init == x = 0
A0 == x = 0 /\ x' = 1
A1 == x = 1 /\ x' = 2
A2 == x = 2 /\ x' = 0
Next == A0 \/ A1 \/ A2
Spec == Init /\ [][Next]_vars /\ WF_vars(A0)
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
