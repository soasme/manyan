---- MODULE RingName ----
\* open:
\* A function kept in `[Ring -> T]` by `EXCEPT` where the steps leave `Ring == 1..2` a name.
EXTENDS Integers, TLAPS
VARIABLE pc
Ring == 1..2
PcOK == pc \in [Ring -> {"a", "b"}]
Init == pc = [i \in Ring |-> "a"]
Next == \E i \in Ring : pc' = [pc EXCEPT ![i] = "b"]
Spec == Init /\ [][Next]_pc
THEOREM PcTyped == Spec => []PcOK
<1>1. Init => PcOK
  BY DEF Init, PcOK
<1>2. PcOK /\ [Next]_pc => PcOK'
  BY DEF PcOK, Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
====
