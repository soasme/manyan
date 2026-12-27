---- MODULE Opc ----
\* open:
\* A module with an instance and an operator constant, `XInit(_)`, extending TLAPS
\* again: the TLAPS theorem `SetExtensionality` binds `x`, the variable of OpcBase, in
\* a module SANY reads (it checks each module apart); the checks run on it as written.
EXTENDS OpcBase, TLAPS
THEOREM Stays == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv
<1>2. Inv /\ [Next]_<<p, x>> => Inv'
  BY DEF Inv, Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
====
