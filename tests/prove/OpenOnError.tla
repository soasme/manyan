---- MODULE OpenOnError ----
\* open: Stays_11 Stays_12 Stays_qed Refines_12 Refines_13 Refines_qed
\* The invariant mentions E, an ENABLED no step unfolds, so it is not known to
\* be a state predicate: Stays is left open, with no Stays_spec, and the proof
\* of Refines, which decides that it is one, fails: it is left open and the
\* file builds. The steps that unfold I stay open too.
EXTENDS Naturals, TLAPS
VARIABLE x
Init == x = 0
Next == x' = 0
Spec == Init /\ [][Next]_x
AInit == x = 0
ANext == x' = 0
ASpec == AInit /\ [][ANext]_x
E == ENABLED Next
I == x = 0 /\ (E \/ TRUE)
THEOREM Stays == Spec => []I
<1>1. Init => I
  BY DEF Init, I
<1>2. I /\ [Next]_x => I'
  BY DEF I, Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
THEOREM Refines == Spec => ASpec
<1>1. Init => AInit
  BY DEF Init, AInit
<1>2. Init => I
  BY DEF Init, I
<1>3. I /\ [Next]_x => I'
  BY DEF I, Next
<1>4. I /\ [Next]_x => [ANext]_x
  BY DEF Next, ANext
<1> QED
  BY <1>1, <1>2, <1>3, <1>4, PTL DEF Spec, ASpec
====
