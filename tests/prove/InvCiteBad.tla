---- MODULE InvCiteBad ----
\* open: Safe_12 Quiet_11
\* InvCite with `Safety == x # 1` and `Calm == x' # 1`, which the step to 1 breaks.
\* Theorems that cite an earlier one, `Spec => []Small`: `Spec => []P` of a step
\* `Small /\ P /\ [Next]_vars => P'`, and `Spec => [][A]_x` of a step
\* `Small /\ [Next]_vars => [A]_vars`. The steps' subscript is `vars == x`.
EXTENDS Naturals, TLAPS
VARIABLE x
vars == x
Init == x = 0
Next == x' = 0 \/ (x = 0 /\ x' = 1) \/ (x = 2 /\ x' = 3)
Spec == Init /\ [][Next]_x
Small == x \in {0, 1}
Safety == x # 1
Calm == x' # 1
Calming == [][Calm]_x
THEOREM Bounded == Spec => []Small
<1>1. Init => Small
  BY DEF Init, Small
<1>2. Small /\ [Next]_vars => Small'
  BY DEF Small, Next, vars
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
THEOREM Safe == Spec => []Safety
<1>1. Init => Safety
  BY DEF Init, Safety
<1>2. Small /\ Safety /\ [Next]_vars => Safety'
  BY DEF Small, Safety, Next, vars
<1> QED
  BY <1>1, <1>2, Bounded, PTL DEF Spec
THEOREM Quiet == Spec => Calming
<1>1. Small /\ [Next]_vars => [Calm]_vars
  BY DEF Small, Calm, Next, vars
<1> QED
  BY <1>1, Bounded, PTL DEF Spec, Calming
====
