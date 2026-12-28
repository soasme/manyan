---- MODULE Tuple ----
\* open:
\* The parts of a tuple known only as a member of an enumerated set or a
\* product.
EXTENDS Naturals, TLAPS
THEOREM Enum == \A t \in {<<1, 2>>} : t[1] = 1 /\ t[2] = 2
  OBVIOUS
THEOREM Cross == \A t \in {1} \X {2} : t[1] = 1 /\ t[2] = 2
  OBVIOUS
THEOREM Picked == (\E <<a, b>> \in {1} \X {2} : a < b) => 1 < 2
<1>1. SUFFICES ASSUME \E <<a, b>> \in {1} \X {2} : a < b PROVE 1 < 2
  OBVIOUS
<1>2. PICK <<a, b>> \in {1} \X {2} : a < b
  BY <1>1
<1>3. a = 1 /\ b = 2
  BY <1>2
<1> QED
  BY <1>3
====
