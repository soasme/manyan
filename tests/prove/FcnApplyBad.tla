---- MODULE FcnApplyBad ----
\* open: MeasureType_11
\* FcnApply without Safety: the difference may leave Nat.
EXTENDS Naturals, TLAPS
CONSTANT Node
VARIABLE counter
TypeOK == counter \in [Node -> [Node -> Nat]]
Safety == \A n, o \in Node : counter[n][n] >= counter[o][n]
DistFun(o) == [n \in Node |-> counter[n][n] - counter[o][n]]
LEMMA MeasureType ==
  ASSUME TypeOK
  PROVE \A o \in Node : DistFun(o) \in [Node -> Nat]
<1>1. ASSUME NEW o \in Node
      PROVE DistFun(o) \in [Node -> Nat]
  BY DEF TypeOK, DistFun
<1> QED
  BY <1>1
====
