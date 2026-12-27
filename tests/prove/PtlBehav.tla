---- MODULE PtlBehav ----
\* open:
\* unread: Done
\* A step `Spec => Inv`, `Spec` temporal, `Inv` not, is read of every behavior
\* (`toLtl` writes `[]Inv` as `ltlBox`): `[]P => P` is `box_sat` at the first
\* step, which the moment form cannot say (see PtlBox). The step is not the
\* theorem's own claim, so a step may cite it.
EXTENDS TLAPS
VARIABLE x
Init == x = 0
Next == x' = x
Inv == x = 0
Spec == Init /\ [][Next]_x /\ []Inv
THEOREM Done == Spec => <>(x = 0)
<1>1. Spec => Inv
  BY PTL DEF Spec
<1>2. Spec => x = 0
  BY <1>1 DEF Inv
<1> QED
  BY <1>2, PTL
====
