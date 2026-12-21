---- MODULE MutexHide ----
\* open: Safety_11 Safety_12 Safety_13
\* <1>1 and <1>2 need Procs (0 is not a process), hidden; <1>3 needs Mutex, not cited.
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
THEOREM Safety == Spec => []Mutex
<1> USE DEF Procs
<1> HIDE DEF Procs
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK
<1>2. Inv /\ [Next]_vars => Inv'
  BY DEF Inv, TypeOK, Next, Enter, Exit, vars
<1>3. Inv => Mutex
  BY DEF Inv
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF Spec
====
