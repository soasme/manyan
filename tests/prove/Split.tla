---- MODULE Split ----
\* open:
\* `Inv'` says of each `x` in `V` what `Inv` says, though the action changes
\* one `v`: the step is proved one case of the action at a time.
EXTENDS TLAPS
CONSTANT V
VARIABLES a, b
vars == <<a, b>>
Init == a = [v \in V |-> "p"] /\ b = [v \in V |-> "i"]
Issue(v) == a[v] = "p" /\ b[v] = "i" /\ a' = [a EXCEPT ![v] = "q"] /\ b' = [b EXCEPT ![v] = "w"]
Redeem(v) == a[v] = "q" /\ b[v] = "w" /\ a' = [a EXCEPT ![v] = "r"] /\ b' = [b EXCEPT ![v] = "d"]
Next == \E v \in V : Issue(v) \/ Redeem(v)
Spec == Init /\ [][Next]_vars
Inv == /\ a \in [V -> {"p", "q", "r"}]
       /\ b \in [V -> {"i", "w", "d"}]
       /\ \A v \in V : \/ a[v] = "p" /\ b[v] = "i"
                       \/ a[v] = "q" /\ b[v] = "w"
                       \/ a[v] = "r" /\ b[v] = "d"
THEOREM Stays == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv
<1>2. Inv /\ [Next]_vars => Inv'
  BY DEF Inv, Next, Issue, Redeem, vars
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
====
