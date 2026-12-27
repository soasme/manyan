---- MODULE PtlBehavBad ----
\* open: Done_11
\* unread: Done
\* PtlBehav's `Spec => Inv` with a false conclusion: `Spec` gives `x = 0`, not
\* `x = 1`, so the step is read of every behavior and stays open.
EXTENDS TLAPS
VARIABLE x
Init == x = 0
Next == x' = x
Inv == x = 0
Spec == Init /\ [][Next]_x /\ []Inv
THEOREM Done == Spec => <>(x = 0)
<1>1. Spec => x = 1
  BY PTL DEF Spec
<1>2. Spec => x = 1
  BY <1>1 DEF Inv
<1> QED
  BY <1>2, PTL
====
