---- MODULE IfStepBad ----
EXTENDS Naturals, TLAPS
VARIABLE x

Step == x' = IF x = 0 THEN 2 ELSE 0
TypeOK == x \in {0, 1}
Init == x = 0
Next == Step
Spec == Init /\ [][Next]_x

\* The IF gives 2, so the step saying x' = 1 is false.
\* open: Typed_12_21_31_41
THEOREM Typed == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_x => TypeOK'
  <2> SUFFICES ASSUME TypeOK, [Next]_x PROVE TypeOK'
    OBVIOUS
  <2>1. CASE Step
    <3>1. CASE x = 0
      <4>1. x' = 1
        BY <2>1, <3>1 DEF Step
      <4>. QED BY <4>1 DEF TypeOK
    <3>2. CASE x # 0
      <4>1. x' = 0
        BY <2>1, <3>2 DEF Step
      <4>. QED BY <4>1 DEF TypeOK
    <3>. QED BY <3>1, <3>2
  <2>2. CASE UNCHANGED x
    BY <2>2 DEF TypeOK
  <2>. QED BY <2>1, <2>2 DEF Next
<1>. QED BY <1>1, <1>2, PTL DEF Spec
====
