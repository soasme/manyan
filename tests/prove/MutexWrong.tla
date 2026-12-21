---- MODULE MutexWrong ----
\* open: Safety_13
\* A false step: owner is a process when one is in its critical section.
EXTENDS Naturals, TLAPS
CONSTANT N
VARIABLES pc, owner
Procs == 1..N
vars == <<pc, owner>>
Init == pc = [p \in Procs |-> "idle"] /\ owner = 0
Enter(p) == pc[p] = "idle" /\ owner = 0 /\ owner' = p /\ pc' = [pc EXCEPT ![p] = "cs"]
Exit(p) == pc[p] = "cs" /\ owner' = 0 /\ pc' = [pc EXCEPT ![p] = "idle"]
Next == \E p \in Procs : Enter(p) \/ Exit(p)
Spec == Init /\ [][Next]_vars
Mutex == \A p, q \in Procs : pc[p] = "cs" /\ pc[q] = "cs" => p = q
TypeOK == pc \in [Procs -> {"idle", "cs"}] /\ owner \in Procs \cup {0}
Inv == TypeOK /\ \A p \in Procs : pc[p] = "cs" <=> owner = p
THEOREM Safety == Spec => [](owner = 0)
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, Procs
<1>2. Inv /\ [Next]_vars => Inv'
  BY DEF Inv, TypeOK, Next, Enter, Exit, vars, Procs
<1>3. Inv => owner = 0
  BY DEF Inv
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF Spec
====
