---- MODULE FcnApply ----
\* open:
\* A function built by `[x \in S |-> e]`, read at a member of `S`.
EXTENDS Naturals, TLAPS
CONSTANT Node
VARIABLE counter
TypeOK == counter \in [Node -> [Node -> Nat]]
Safety == \A n, o \in Node : counter[n][n] >= counter[o][n]
DistFun(o) == [n \in Node |-> counter[n][n] - counter[o][n]]
LEMMA MeasureType ==
  ASSUME TypeOK, Safety
  PROVE \A o \in Node : DistFun(o) \in [Node -> Nat]
<1>1. ASSUME NEW o \in Node
      PROVE DistFun(o) \in [Node -> Nat]
  BY DEF TypeOK, Safety, DistFun
<1> QED
  BY <1>1
====
