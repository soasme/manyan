---- MODULE PtlBehav ----
\* open: Done_11 Done_12
\* unread: Done
\* A step `Spec => Inv`, `Spec` temporal, `Inv` not, is written of every behavior
\* (`toLtl` writes `[]Inv` as `ltlBox`), where the moment form cannot say `[]P => P`
\* (see PtlBox). Nothing shows that statement implies the step as `tden` reads
\* it, so it is left open, and no `Done_holds` is assembled of it.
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
