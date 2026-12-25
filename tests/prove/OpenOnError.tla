---- MODULE OpenOnError ----
\* open: Stays_qed Refines_qed
\* The invariant calls an operator with a parameter, which INV1 here does not
\* cover: Stays is left open, with no Stays_spec, and the proof of Refines,
\* which decides it, fails: its step is left open and the file still builds.
EXTENDS Naturals, TLAPS
VARIABLE x
Is(n) == x = n
Init == x = 0
Next == x' = 0
Spec == Init /\ [][Next]_x
AInit == x = 0
ANext == x' = 0
ASpec == AInit /\ [][ANext]_x
I == Is(0)
THEOREM Stays == Spec => []I
<1>1. Init => I
  BY DEF Init, I, Is
<1>2. I /\ [Next]_x => I'
  BY DEF I, Is, Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
THEOREM Refines == Spec => ASpec
<1>1. Init => AInit
  BY DEF Init, AInit
<1>2. Init => I
  BY DEF Init, I, Is
<1>3. I /\ [Next]_x => I'
  BY DEF I, Is, Next
<1>4. I /\ [Next]_x => [ANext]_x
  BY DEF Next, ANext
<1> QED
  BY <1>1, <1>2, <1>3, <1>4, PTL DEF Spec, ASpec
====
