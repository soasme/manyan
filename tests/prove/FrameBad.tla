---- MODULE FrameBad ----
\* open: Stays_12
\* Frame with an action that sets y to 2: the clause of y is not kept, and the step is false.
EXTENDS Naturals, TLAPS
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == (y' = 2 /\ UNCHANGED x) \/ (x' = 1 /\ UNCHANGED y)
Spec == Init /\ [][Next]_<<x, y>>
Small == x \in {0, 1} /\ y \in {0, 1}
THEOREM Stays == Spec => []Small
<1>1. Init => Small
  BY DEF Init, Small
<1>2. Small /\ [Next]_<<x, y>> => Small'
  BY DEF Small, Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
====
