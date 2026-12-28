---- MODULE InstRecord ----
\* open:
\* A refinement through a substituted name, `C!m`, of a state of records: its start and each of its steps, read as a function of its fields.
EXTENDS Naturals, TLAPS
CONSTANT P
VARIABLE s
T == [lo: Nat, hi: Nat]
TypeOK == s \in [P -> T]
Init == s = [p \in P |-> [lo |-> 0, hi |-> 0]]
Set(p, b) == /\ s[p].lo < b
             /\ s' = [s EXCEPT ![p].lo = b]
Next == \E p \in P, b \in Nat : Set(p, b)
Spec == Init /\ [][Next]_s
m == [p \in P |-> s[p].lo]
C == INSTANCE InstRecordBase
THEOREM Refines == Spec => C!Spec
<1>1. Init => C!Init
  BY DEF Init, C!Init, m
<1>2. Init => TypeOK
  BY DEF Init, TypeOK, T
<1>3. TypeOK /\ [Next]_s => TypeOK'
  BY DEF TypeOK, T, Next, Set
<1>4. TypeOK /\ [Next]_s => [C!Next]_m
  <2>1. UNCHANGED s => UNCHANGED m
    BY DEF m
  <2>2. TypeOK /\ Next => C!Next
    <3> SUFFICES ASSUME NEW p \in P, NEW b \in Nat, TypeOK, Set(p, b)
                 PROVE C!Raise(p, b)
      BY DEF Next, C!Next
    <3>1. m[p] < b
      BY DEF Set, m
    <3>2. m' = [m EXCEPT ![p] = b]
      BY DEF Set, m, TypeOK, T
    <3>3. QED
      BY <3>1, <3>2 DEF C!Raise
  <2>3. QED
    BY <2>1, <2>2
<1> QED
  BY <1>1, <1>2, <1>3, <1>4, PTL DEF Spec, C!Spec
====
