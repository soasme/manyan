---- MODULE SplitBad ----
\* Split with Redeem leaving `b[v]` at "i": that step is false, left open.
\* open: Stays_12
EXTENDS TLAPS
CONSTANT V
VARIABLES a, b
vars == <<a, b>>
Init == a = [v \in V |-> "p"] /\ b = [v \in V |-> "i"]
Issue(v) == a[v] = "p" /\ b[v] = "i" /\ a' = [a EXCEPT ![v] = "q"] /\ b' = [b EXCEPT ![v] = "w"]
Redeem(v) == a[v] = "q" /\ b[v] = "w" /\ a' = [a EXCEPT ![v] = "r"] /\ b' = [b EXCEPT ![v] = "i"]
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
