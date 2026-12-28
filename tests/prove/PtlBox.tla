---- MODULE PtlBox ----
\* open: Stays_11
\* A step `BY PTL` that reads `[]Inv` of a hypothesis as `Inv`. The step's claim
\* `Spec => Inv` names its temporal formula, so it is read of one moment, where
\* `[]` is `default`, a value the axioms do not fix (`Den.lean`): no model
\* axiom gives `holds ([] p) -> holds p`, and the step stays open. Init does not
\* give Inv (`x \in Nat`), so that only `[]Inv` can.
EXTENDS Naturals, TLAPS
VARIABLE x
Init == x \in Nat
Next == x' = x
Inv == x = 0
Spec == Init /\ [][Next]_x /\ []Inv
THEOREM Stays == Spec => Inv
<1>1. Spec => Inv
  BY PTL DEF Spec
<1> QED
  BY <1>1
====
