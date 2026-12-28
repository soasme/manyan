---- MODULE OpSymBad ----
\* open: Safe_12
\* `x - 1` is no natural number at 0: the step that needs it stays open.
EXTENDS Naturals, TLAPS
VARIABLE x
a ** b == a - b
a | b == a \in Nat /\ b \in Nat
a \prec b == a < b
Init == x = 0
Next == x < 3 /\ x' = x ** 1
Spec == Init /\ [][Next]_x
TypeOK == x \in Nat
THEOREM Safe == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_x => TypeOK'
  BY DEF TypeOK, Next, **
<1>3. TypeOK => x | x
  BY DEF TypeOK, |
<1>4. TypeOK => x \prec (x + 1)
  BY DEF TypeOK, \prec
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
====
