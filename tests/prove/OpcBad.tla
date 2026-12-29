---- MODULE OpcBad ----
\* open: Stays_12
\* Opc with a claim that p stays 0: false, so the step is open, as the module is read.
EXTENDS OpcBase, TLAPS
THEOREM Stays == Spec => [](p = 0)
<1>1. Init => p = 0
  BY DEF Init
<1>2. (p = 0) /\ [Next]_<<p, x>> => (p = 0)'
  BY DEF Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
====
