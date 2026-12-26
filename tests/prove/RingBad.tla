---- MODULE RingBad ----
\* open: Typed_12 Started
\* Ring with a value outside the set, and `N` that may be 0, so `Ring` empty.
EXTENDS Integers, TLAPS
CONSTANT N
ASSUME NAssump == N \in Nat
VARIABLES pc, y
vars == <<pc, y>>
Ring == 0..N-1
TypeOK == /\ pc \in [Ring -> {"a", "b"}]
          /\ y \in [Ring -> {0, 1}]
Some == \E i \in Ring : pc[i] = "a"
Init == /\ pc = [i \in Ring |-> "a"]
        /\ y = [i \in Ring |-> 0]
Step(i) == /\ pc' = [pc EXCEPT ![i] = "b"]
           /\ y' = [y EXCEPT ![i] = y[(i-1) % N] + 1]
Next == \E i \in Ring : Step(i)
Spec == Init /\ [][Next]_vars
THEOREM Typed == Spec => []TypeOK
<1>1. Init => TypeOK
  BY NAssump DEF Init, TypeOK, Ring
<1>2. TypeOK /\ [Next]_vars => TypeOK'
  BY NAssump DEF TypeOK, Next, Step, vars, Ring
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
THEOREM Started == Init => Some
  BY NAssump DEF Init, Some, Ring
====
