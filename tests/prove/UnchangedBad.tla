---- MODULE UnchangedBad ----
\* open: Keeps
\* UNCHANGED of a variable the invariant does not read does not keep it.
EXTENDS Integers, TLAPS
VARIABLES pc, lock
Procs == 1..2
Inv == /\ pc \in [Procs -> {"a", "b"}]
       /\ \A i, j \in Procs : i # j => ~(pc[i] = "b" /\ pc[j] = "b")
THEOREM Keeps == Inv /\ UNCHANGED lock => Inv'
  BY DEF Inv
====
