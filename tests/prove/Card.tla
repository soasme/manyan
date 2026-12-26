---- MODULE Card ----
\* open:
\* A set that holds at most one value, as Consensus has it: the facts of Sets' CardinalityZero
\* and CardinalityOne, which BY cites, come of its axiom.
EXTENDS CardLib
CONSTANT Value
VARIABLE chosen
Init == chosen = {}
Next == chosen = {} /\ \E v \in Value : chosen' = {v}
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
