---- MODULE Unchanged ----
\* open:
\* An invariant over a constant set `Procs`, which its proof leaves folded, kept
\* by UNCHANGED of its variables: `Procs` is as much at the next state.
EXTENDS Integers, TLAPS
VARIABLES pc, lock
vars == <<pc, lock>>
Procs == 1..2
Inv == /\ pc \in [Procs -> {"a", "b"}]
       /\ \A i, j \in Procs : i # j => ~(pc[i] = "b" /\ pc[j] = "b")
THEOREM Keeps == Inv /\ UNCHANGED vars => Inv'
  BY DEF Inv, vars
====
