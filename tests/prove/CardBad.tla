---- MODULE CardBad ----
\* open: Invariance_12
\* As Card, with two values chosen at once: the cardinality is not at most one.
EXTENDS CardLib
CONSTANT Value
VARIABLE chosen
Init == chosen = {}
Next == chosen = {} /\ \E u, v \in Value : chosen' = {u, v}
Inv == /\ chosen \subseteq Value
       /\ IsFiniteSet(chosen)
       /\ Cardinality(chosen) \leq 1
THEOREM Invariance == Init /\ [][Next]_chosen => []Inv
<1>1. Init => Inv
  BY CardinalityZero DEF Init, Inv
<1>2. Inv /\ [Next]_chosen => Inv'
  BY CardinalityOne DEF Next, Inv
<1>3. QED
  BY <1>1, <1>2, PTL
====
