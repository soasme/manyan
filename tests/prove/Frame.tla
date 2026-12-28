---- MODULE Frame ----
\* open:
\* A clause of the invariant whose variable an action leaves UNCHANGED holds after it
\* as before (`tla_frame`); the clause of the variable it sets, from the action.
EXTENDS Naturals, TLAPS
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == (y' = 1 /\ UNCHANGED x) \/ (x' = 1 /\ UNCHANGED y)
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
