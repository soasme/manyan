---- MODULE Ring ----
\* open:
\* Functions on the ring `Ring == 0..N-1`, kept in their sets by `EXCEPT`: `Ring` is
\* a name the steps leave as it is, the index `(i-1) % N` is in `Ring`, and
\* `\E i \in Ring` has the witness `0`, as `N > 0`.
EXTENDS Integers, TLAPS
CONSTANT N
ASSUME NAssump == N \in Nat /\ N > 0
VARIABLES pc, y
vars == <<pc, y>>
Ring == 0..N-1
TypeOK == /\ pc \in [Ring -> {"a", "b"}]
          /\ y \in [Ring -> {0, 1}]
Some == \E i \in Ring : pc[i] = "a"
Init == /\ pc = [i \in Ring |-> "a"]
        /\ y = [i \in Ring |-> 0]
Step(i) == /\ pc' = [pc EXCEPT ![i] = "b"]
           /\ y' = [y EXCEPT ![i] = y[(i-1) % N]]
Next == \E i \in Ring : Step(i)
Spec == Init /\ [][Next]_vars
THEOREM Typed == Spec => []TypeOK
<1>1. Init => TypeOK
  BY NAssump DEF Init, TypeOK, Ring
<1>2. TypeOK /\ [Next]_vars => TypeOK'
  BY NAssump DEF TypeOK, Next, Step, vars
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
THEOREM Started == Init => Some
  BY NAssump DEF Init, Some, Ring
====
